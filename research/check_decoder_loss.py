"""Exact small-instance controls for COMPUTATIONAL-ROUTES.md. Standard library only."""

from fractions import Fraction
from itertools import product
from random import Random


def value(form, assignment):
    """A term is a variable bit mask. Mask zero is the constant monomial."""
    return sum((assignment & term) == term for term in form) % 2


def phase_sum(form, dimension):
    """Sum of (-1)^form over the cube, eliminating coupled variables in pairs."""
    form = set(form)
    remaining = dimension
    eliminated_pairs = 0
    while True:
        pair = next((term for term in form if term.bit_count() == 2), None)
        if pair is None:
            if form - {0}:
                return 0
            return (-1 if 0 in form else 1) * (1 << (remaining + eliminated_pairs))
        x = pair & -pair
        y = pair ^ x
        form.remove(pair)
        left = [term ^ x for term in form if term & x]
        right = [term ^ y for term in form if term & y]
        form = {term for term in form if not term & pair}
        for a in left:
            for b in right:
                form.symmetric_difference_update({a | b})
        remaining -= 2
        eliminated_pairs += 1


def zero_count(equations, dimension):
    """Count common zeros by expanding the product of character projectors."""
    phases = [set()]
    for equation in equations:
        phases += [phase ^ equation for phase in phases]
    numerator = sum(phase_sum(phase, dimension) for phase in phases)
    count, remainder = divmod(numerator, 1 << len(equations))
    assert not remainder
    return count


def pin_first(form, bit):
    pinned = set()
    for term in form:
        if bit or not term & 1:
            pinned.symmetric_difference_update({term >> 1})
    return pinned


def image_witness(clauses, decoder, dimension):
    # Literal truth values are Boolean quadratics. A clause fails at their common zeros.
    active = [clause for clause in clauses if zero_count(clause, dimension)]
    for selected in product(*active):
        equations = [literal ^ {0} for literal in selected]  # demand that each is true
        if zero_count(equations, dimension) == 0:
            continue
        assignment = 0
        for i in range(dimension):
            zero_child = [pin_first(form, 0) for form in equations]
            if zero_count(zero_child, dimension - i - 1):
                equations = zero_child
            else:
                assignment |= 1 << i
                equations = [pin_first(form, 1) for form in equations]
        return tuple(value(form, assignment) for form in decoder)
    return None


def main():
    dimension = 4
    terms = [t for t in range(1 << dimension) if t.bit_count() <= 2]
    for mask in range(1 << len(terms)):
        form = {t for i, t in enumerate(terms) if mask >> i & 1}
        assert phase_sum(form, dimension) == sum(
            (-1) ** value(form, z) for z in range(1 << dimension)
        )

    rng = Random(20261210)
    for _ in range(200):
        decoder = [{t for t in terms if rng.randrange(2)} for _ in range(4)]
        signed = [[(rng.randrange(4), rng.randrange(2)) for _ in range(rng.randrange(4))]
                  for _ in range(rng.randrange(5))]
        clauses = [[decoder[i] ^ ({0} if neg else set()) for i, neg in clause]
                   for clause in signed]
        images = {tuple(value(form, z) for form in decoder) for z in range(1 << dimension)}
        models = {x for x in images if all(any(x[i] ^ neg for i, neg in clause)
                                           for clause in signed)}
        result = image_witness(clauses, decoder, dimension)
        assert (result in models) if models else (result is None)

    # The width-three, degree-two 1/64 lower bound is attained on six latent bits.
    assert zero_count([{0, 3}, {0, 12}, {0, 48}], 6) == 1

    # Compare expected violations from direct enumeration with the gradient example.
    grid = [Fraction(i, 4) for i in range(5)]
    corners = list(product(range(2), repeat=3))
    for x, y, z in product(grid, repeat=3):
        expectation = Fraction()
        for a, b, c in corners:
            prob = (x if a else 1-x) * (y if b else 1-y) * (z if c else 1-z)
            expectation += prob * ((1-a) + (a != b) + (a != c))
        assert expectation == 1 + x + y + z - 2*x*y - 2*x*z
    print("Passed: 2048 phase sums, 200 signed decoder cases, 1/64 case, 125 gradient grid points.")


if __name__ == "__main__":
    main()
