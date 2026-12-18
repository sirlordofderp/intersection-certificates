"""Check SAT-Ω source identities and optionally replay audited declarations under Lake."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, reason):
    if not ok:
        raise SystemExit(reason)


def integrity(data):
    files = set()
    modules = set()
    names = set()
    for entry in data["modules"]:
        stem = entry["module"]
        require(stem not in modules, f"Repeated module {stem}")
        modules.add(stem)
        original = entry["4.8.0"]["axioms"]
        require(names.isdisjoint(original), f"Repeated declaration in {stem}")
        names.update(original)
        for version in data["mathlib"]:
            item = entry[version]
            path = ROOT / item["path"]
            require(path.stem == stem and path.is_file(), str(path))
            files.add(path)
            require(hashlib.sha256(path.read_bytes()).hexdigest() == item["sha256"], str(path))
            require(item["axioms"].keys() == original.keys(), stem)
            for name, axioms in item["axioms"].items():
                require(set(axioms) <= STANDARD, name)
    require(files == set((ROOT / "sources").rglob("*.lean")), "Unindexed or missing file")
    print(f"Integrity passed for {len(modules)} modules, {len(files)} files, {len(names)} names.", flush=True)


def replay(item):
    path = ROOT / item["path"]
    checks = "\n".join("#print axioms " + n for n in item["axioms"])
    with tempfile.TemporaryDirectory() as d:
        copy = Path(d) / path.name
        copy.write_bytes(path.read_bytes() + b"\n" + checks.encode() + b"\n")
        proc = subprocess.run(["lean", "--root=" + d, str(copy)], stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, encoding="utf8")
        require(proc.returncode == 0, proc.stdout)
        pattern = r"'([^'\r\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
        seen = {}
        for name, raw in re.findall(pattern, proc.stdout):
            ax = sorted(a.strip() for a in raw.split(",") if a.strip())
            require(seen.setdefault(name, ax) == ax, name)
        for name, expected in item["axioms"].items():
            require(seen.get(name) == sorted(expected), f"{name} has an unexpected axiom report")
        return len(item["axioms"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", choices=["4.36.0", "4.8.0"])
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    data = json.loads((ROOT / "audit.json").read_bytes())
    integrity(data)
    if not args.replay:
        return
    version = args.replay
    lean = subprocess.check_output(["lean", "--version"], text=True)
    require(f"version {version}," in lean, lean)
    mathlib = Path(".lake/packages/mathlib") if version == "4.36.0" else Path.cwd()
    head = subprocess.check_output(["git", "-C", str(mathlib), "rev-parse", "HEAD"], text=True).strip()
    require(head == data["mathlib"][version], "Unexpected Mathlib revision")
    with ThreadPoolExecutor(args.jobs) as pool:
        results = list(pool.map(replay, (m[version] for m in data["modules"])))
    print(f"Lean {version} passed {len(results)} modules and {sum(results)} named checks.")


if __name__ == "__main__":
    main()
