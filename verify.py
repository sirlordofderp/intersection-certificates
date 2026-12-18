"""Build the pinned Lean package, audit its research theorems, and replay the experiments."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
RESEARCH = ROOT / "research"
MODULES = ("ClauseIntervals", "ClauseTrees", "ClauseSpan", "IntersectionOrder", "CutDegree",
           "ParityDecision", "AffineShortfall", "OrderedAffine", "ReciprocalHull",
           "DirectedProbe", "RainbowProbe", "SelectorLift", "ExceptionalDiagonal", "TerminalCircuit",
           "Rigidity", "ChoiceRigidity", "CycleList", "CycleUpper", "UniformCertificates", "WeightedEvaluation",
           "FaceProbe", "AffineElimination", "QuadraticWitness", "HighRankPadding", "NormContraction",
           "PfaffianSlice", "FullSpanTarget", "LocalSelector", "TailCover", "SpinGram", "ParityRetraction",
           "SwitchedPencil", "CollectiveJoin", "PairedSection", "PrincipalParity", "TargetCover",
           "CycleElimination", "PhaseCover", "WindingLift", "WindingNetwork", "WindingProgram", "CutGram",
           "LocalHit", "CodedTransport", "OmegaProjection", "OmegaCharts",
           "OmegaLinear", "OmegaRepair", "OmegaKeys")
EXPERIMENTS = {
    "check_experiments.py": "experiments.json",
    "check_clause_trees.py": "tree-experiments.json",
    "check_intersection_order.py": "order-experiments.json",
    "check_cut_degree.py": "cut-experiments.json",
    "check_parity_sat.py": "parity-experiments.json",
    "check_affine_shortfall.py": "affine-shortfall-experiments.json",
    "check_ordered_affine.py": "ordered-affine-experiments.json",
    "check_reciprocal_affine.py": "reciprocal-experiments.json",
    "check_directed_probe.py": "directed-probe-experiments.json",
    "check_component_probe.py": "component-probe-experiments.json",
    "check_path_probe.py": "path-probe-experiments.json",
    "check_probe_degree.py": "probe-degree-experiments.json",
    "check_weighted_evaluation.py": "weighted-evaluation-experiments.json",
    "check_face_probe.py": "face-probe-experiments.json",
    "check_affine_elimination.py": "affine-elimination-experiments.json",
    "check_quadratic_witness.py": "quadratic-witness-experiments.json",
    "check_signed_bounds.py": "signed-bound-experiments.json",
    "check_collective_projection.py": "collective-projection-experiments.json",
    "check_high_rank_padding.py": "high-rank-padding-experiments.json",
    "check_norm_contraction.py": "norm-contraction-experiments.json",
    "check_pfaffian_slice.py": "pfaffian-slice-experiments.json",
    "check_full_span_target.py": "full-span-experiments.json",
    "check_local_selector.py": "local-selector-experiments.json",
    "check_tail_cover.py": "tail-cover-experiments.json",
    "check_joint_failures.py": "joint-failure-experiments.json",
    "check_spin_gram.py": "spin-gram-experiments.json",
    "check_template_transfer.py": "template-transfer-experiments.json",
    "check_boolean_flat.py": "boolean-flat-experiments.json",
    "check_parity_retraction.py": "parity-retraction-experiments.json",
    "check_switched_pencil.py": "switched-pencil-experiments.json",
    "check_collective_join.py": "collective-join-experiments.json",
    "check_paired_section.py": "paired-section-experiments.json",
    "check_principal_parity.py": "principal-parity-experiments.json",
    "check_principal_lattice.py": "principal-lattice-experiments.json",
    "check_syndrome_projection.py": "syndrome-projection-experiments.json",
    "check_target_cover.py": "target-cover-experiments.json",
    "check_target_layers.py": "target-layers-experiments.json",
    "check_cycle_elimination.py": "cycle-elimination-experiments.json",
    "check_phase_cover.py": "phase-cover-experiments.json",
    "check_winding.py": "winding-experiments.json",
    "check_winding_network.py": "winding-network-experiments.json",
    "check_winding_program.py": "winding-program-experiments.json",
    "check_cut_gram.py": "cut-gram-experiments.json",
    "check_recurrence.py": "recurrence-experiments.json",
    "check_coded_transport.py": "coded-transport-experiments.json",
    "check_omega.py": "omega-experiments.json",
    "check_phase_barrier.py": "phase-barrier-experiments.json",
    "check_block_sum.py": "block-sum-experiments.json",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(command, *, input_text=None, capture=True):
    result = subprocess.run(command, cwd=ROOT, text=True, encoding="utf-8",
                            input=input_text, capture_output=capture)
    if result.returncode:
        if capture:
            sys.stderr.write(result.stdout + result.stderr)
        result.check_returncode()
    return result.stdout if capture else ""


def main():
    args = argparse.ArgumentParser()
    args.add_argument("--fetch-cache", action="store_true", help="fetch the imported Mathlib modules")
    args.add_argument("--report", type=Path, help="write machine-readable verification results")
    options = args.parse_args()
    lake = shutil.which("lake")
    if lake is None:
        lake = str(Path.home() / ".elan" / "bin" / ("lake.exe" if os.name == "nt" else "lake"))
    if options.fetch_cache:
        files = list(RESEARCH.glob("*.lean")) + list((ROOT/"PEqualNP").rglob("*.lean"))
        imports = {i for f in files for i in re.findall(r"^import (Mathlib\.\S+)", f.read_text("utf-8"), re.M)}
        run([lake, "exe", "cache", "get", *sorted(imports)], capture=False)
    run([lake, "build"], capture=False)
    version = run([lake, "env", "lean", "--version"]).strip()
    pin = (ROOT/"lean-toolchain").read_text("utf-8").strip().rsplit(":v", 1)[-1]
    if f"version {pin}," not in version:
        raise RuntimeError("unexpected Lean version")
    manifest = json.loads((ROOT/"lake-manifest.json").read_text("utf-8"))
    mathlib_pin = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
    installed = run(["git", "-C", str(ROOT/".lake/packages/mathlib"), "rev-parse", "HEAD"]).strip()
    if installed != mathlib_pin:
        raise RuntimeError("unexpected Mathlib revision")
    sources = {}
    names = []
    for m in MODULES:
        data = (RESEARCH/f"{m}.lean").read_bytes()
        source = data.decode("utf-8")
        sources[m] = sha256(source.replace("\r\n", "\n").encode()).hexdigest()
        names.extend(f"{m}.{name}" for name in re.findall(
            r"^(?:@\[[^\n]*?\]\s+)?(?:theorem|lemma)\s+([\w.']+)", source, re.M))
    code = "\n".join([*(f"import {m}" for m in MODULES), *(f"#print axioms {n}" for n in names)])
    audit = run([lake, "env", "lean", "--stdin"], input_text=code+"\n")
    if re.search(r"\b(error|warning):", audit):
        raise RuntimeError(audit)
    axioms = {}
    for n in names:
        match = re.search(rf"'{re.escape(n)}' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", audit)
        if not match:
            raise RuntimeError(f"missing audit for {n}")
        ax = sorted(v.strip() for v in (match.group(1) or "").split(",") if v.strip())
        if set(ax)-ALLOWED:
            raise RuntimeError(f"unexpected axioms for {n}: {ax}")
        axioms[n] = ax
    reports = {}
    for script, expected in EXPERIMENTS.items():
        report = json.loads(run([sys.executable, "-E", "-B", str(RESEARCH/script)]))
        if report != json.loads((RESEARCH/expected).read_text("utf-8-sig")):
            raise RuntimeError(f"{script} differs from {expected}")
        reports[script] = "matched"
    result = dict(lean=version, mathlib=installed, source_sha256_lf=sources, axioms=axioms, experiments=reports)
    if options.report:
        options.report.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(f"PASS. {len(names)} theorem audits and {len(reports)} experiment suites.")


if __name__ == "__main__":
    main()
