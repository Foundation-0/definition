#!/usr/bin/env python3
"""Exact rational replay of the F0-C lattice and supremum certificates."""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass, field
from enum import Enum
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import product
from math import factorial, gcd
from pathlib import Path
import json
import sys
from typing import Callable, Iterable

HERE = Path(__file__).resolve().parent
CORE = HERE.parent / "lean"
CORE_PINS = {
    "Definition.lean": "444fdffea2341011cf695c70fe7cda4a2440750bc75bc19060b03d52a4f645e9",
    "Definition/AdelicSlope.lean": "35bdef94f91d5d11c5655de86d42f6d2f9c475abac47b2e290283c2426d3c469",
    "Definition/CatZero.lean": "b2b854d37a44ef5ee87340742edb4b1573adaee4b7ef1eaf637f727ebcac0205",
    "Definition/PiBase.lean": "586d21a011dab34e50d1c6a67aebff6aa77ed53536c01d960f8392a03538e091",
    "Definition/PlaceLattices.lean": "5b313e8585965613b259a36a1769a254350e315f96a23d01fbef063ee9e16d0e",
    "Definition/Premodule.lean": "daa3bbc8c5157308ead154d31dbadfebba2a0a654011b3b6a73ad3de389ae649",
    "Definition/ResidualEqualizer.lean": "7cc50c21b3c6850773e62eda8b15ded904cd63c825b810a207c49fbc072398aa",
    "Definition/Witnesses.lean": "5c6b379fbd558924a7b068be042ebb683c24cd93f4f763a8a3d9dcccd9d2e061",
}
DEPTH = 30
DENOMINATOR = 25
RAY_WIDTH = 5
MATRICES = range(4)
SHIFTS = (-2, -1, 0, 1, 2)
T_GEN = 1
IDENTITY = 0


class ErrorCode(str, Enum):
    NON_CONCAVE_PROFILE = "NON_CONCAVE_PROFILE"
    NEGATIVE_STEP = "NEGATIVE_STEP"
    CEILING_EXCEEDED = "CEILING_EXCEEDED"
    BROKEN_ISRAY = "BROKEN_ISRAY"
    MODULARITY_VIOLATION = "MODULARITY_VIOLATION"
    VAL_TWIST_DRIFT = "VAL_TWIST_DRIFT"
    INDEX_MISMATCH = "INDEX_MISMATCH"
    BROKEN_SATURATION = "BROKEN_SATURATION"
    INVALID_HEIGHT_BUDGET = "INVALID_HEIGHT_BUDGET"
    FOURIER_BOUND_BREACH = "FOURIER_BOUND_BREACH"
    UPSTREAM_CORE_TAMPERED = "UPSTREAM_CORE_TAMPERED"
    HELPER_DIGEST_DRIFT = "HELPER_DIGEST_DRIFT"
    DECOY_SURVIVED = "DECOY_SURVIVED"
    MISSING_EQUIVARIANCE_PERTURB = "MISSING_EQUIVARIANCE_PERTURB"
    VACUOUS_MAX_DROP = "VACUOUS_MAX_DROP"
    BAD_POSITIVE_CONTROL = "BAD_POSITIVE_CONTROL"
    DROPPED_FRAME = "DROPPED_FRAME"
    FLOAT_FORBIDDEN = "FLOAT_FORBIDDEN"
    BARE_ASSERT_DETECTED = "BARE_ASSERT_DETECTED"
    COMPOUND_FALSIFIED_AUDIT_PARSE = "COMPOUND_FALSIFIED_AUDIT_PARSE"
    CS33_NO_INPUT = "CS33_NO_INPUT"
    CLAIM_WITNESS_MISMATCH = "CLAIM_WITNESS_MISMATCH"
    CORE_AXIOM_VIOLATION = "CORE_AXIOM_VIOLATION"
    INVALID_INPUT = "INVALID_INPUT"
    SOURCE_HYGIENE = "SOURCE_HYGIENE"
    FAULT_SUITE_FAILURE = "FAULT_SUITE_FAILURE"
    BAD_EQUIVARIANCE = "BAD_EQUIVARIANCE"
    HARNESS_HARD_ZERO_BROKEN = "HARNESS_HARD_ZERO_BROKEN"
    README_INTEGRITY_FAILED = "README_INTEGRITY_FAILED"


class VerificationError(ValueError):
    def __init__(self, message: str, code: ErrorCode):
        self.code = code
        super().__init__(f"{code.value}: {message}")


def require(cond: bool, msg: str, code: ErrorCode) -> None:
    if not cond:
        raise VerificationError(msg, code)


def exact(value: int | Q) -> Q:
    require(type(value) is not float, "binary float in exact input", ErrorCode.FLOAT_FORBIDDEN)
    require(type(value) in (int, Q), "expected an integer or Fraction", ErrorCode.INVALID_INPUT)
    return Q(value)


def integer(value: int) -> int:
    require(type(value) is not float, "binary float in an integer field", ErrorCode.FLOAT_FORBIDDEN)
    require(type(value) is int, "expected an integer", ErrorCode.INVALID_INPUT)
    return value


def verify_pins(root: Path, pins: dict[str, str], code: ErrorCode) -> tuple[str, ...]:
    for name, expected in pins.items():
        try:
            digest = sha256((root / name).read_bytes()).hexdigest()
        except OSError:
            raise VerificationError(f"could not read {name}", code) from None
        require(digest == expected, f"SHA-256 mismatch for {name}", code)
    return tuple(pins)


def verify_upstream(root: Path = CORE) -> tuple[str, ...]:
    return verify_pins(root, CORE_PINS, ErrorCode.UPSTREAM_CORE_TAMPERED)


@dataclass
class Frames:
    keys: set[tuple[str, ...]] = field(default_factory=set)

    def mark(self, category: str, *parts: object) -> None:
        key = (category, *map(str, parts))
        require(key not in self.keys, f"duplicate frame {key}", ErrorCode.DROPPED_FRAME)
        self.keys.add(key)

    def counts(self) -> dict[str, int]:
        return dict(sorted(Counter(key[0] for key in self.keys).items()))


def checked_steps(steps: Iterable[int | Q]) -> tuple[Q, ...]:
    result = tuple(map(exact, steps))
    require(bool(result), "profile needs at least one step", ErrorCode.INVALID_INPUT)
    require(all(step >= 0 for step in result), "negative profile step", ErrorCode.NEGATIVE_STEP)
    require(result[0] <= 1, "first step exceeds arity one", ErrorCode.CEILING_EXCEEDED)
    require(all(left >= right for left, right in zip(result, result[1:])),
            "profile steps increase", ErrorCode.NON_CONCAVE_PROFILE)
    return result


@dataclass(frozen=True)
class Profile:
    name: str
    step: Callable[[int], Q]
    support: int | None = None

    def prefix(self, length: int) -> tuple[Q, ...]:
        return tuple(self.step(n) for n in range(length))

    def index(self, n: int) -> Q:
        require(integer(n) >= 0, "depth must be a natural number", ErrorCode.INVALID_INPUT)
        return realize_prefix(self.prefix(max(1, n))).truncatedIndex(T_GEN, True, n)


def finite_profile(name: str, steps: Iterable[int | Q]) -> Profile:
    values = checked_steps(steps)
    support = max((j + 1 for j, step in enumerate(values) if step), default=0)
    return Profile(name, lambda n: values[n] if n < support else Q(0), support)


@dataclass(frozen=True)
class Atom:
    depth: int
    weight: Q

    def __post_init__(self) -> None:
        require(integer(self.depth) >= 0, "invalid atom depth", ErrorCode.INVALID_INPUT)
        object.__setattr__(self, "weight", exact(self.weight))
        require(self.weight >= 0, "negative atom weight", ErrorCode.NEGATIVE_STEP)


Lattice = tuple[int, ...]


def checked_lattice(lattice: Lattice) -> Lattice:
    if any(type(x) is not int for x in lattice):
        for x in lattice:
            integer(x)
    return lattice


@dataclass(frozen=True)
class BarePlaceModule:
    atoms: tuple[Atom, ...]

    def __post_init__(self) -> None:
        require(sum(atom.weight for atom in self.atoms) > 0, "no positive atom weight",
                ErrorCode.INVALID_INPUT)

    @property
    def active(self) -> tuple[Atom, ...]:
        # Equality of lattices ignores null atoms. Every active coordinate has positive mass.
        return tuple(atom for atom in self.atoms if atom.weight)

    @property
    def basePow(self) -> Lattice:
        return (0,) * len(self.active)

    @staticmethod
    def compMat(left: int, right: int) -> int:
        return integer(left) + integer(right)

    def image_exponents(self, lattice: Lattice, matrix: int) -> Lattice:
        shift = integer(matrix)
        return tuple(x + shift * atom.depth for x, atom in zip(checked_lattice(lattice), self.active, strict=True))

    def hom(self, source: Lattice, target: Lattice, matrix: int = IDENTITY) -> bool:
        return all(x >= y for x, y in zip(self.image_exponents(source, matrix), checked_lattice(target), strict=True))

    def mapSup(self, source: Lattice, matrix: int, target: Lattice) -> Lattice:
        return tuple(min(x, y) for x, y in zip(self.image_exponents(source, matrix), checked_lattice(target), strict=True))

    def infComap(self, source: Lattice, matrix: int, target: Lattice) -> Lattice:
        return tuple(max(x, y) for x, y in
                     zip(checked_lattice(source), self.image_exponents(target, -integer(matrix)), strict=True))

    @staticmethod
    def twist(lattice: Lattice, shift: int) -> Lattice:
        shift = integer(shift)
        return tuple(x + shift for x in checked_lattice(lattice))

    def val(self, lattice: Lattice) -> Q:
        weights = tuple(atom.weight for atom in self.active)
        return -sum((x * w for x, w in zip(checked_lattice(lattice), weights, strict=True)), Q(0)) / sum(weights)

    def ball(self, n: int) -> Lattice:
        return self.twist(self.basePow, n)


@dataclass(frozen=True)
class BareIntegralStructure:
    place: BarePlaceModule

    @staticmethod
    def integral(matrix: int) -> bool:
        return integer(matrix) >= 0

    @staticmethod
    def rank_map_sup(source: bool, matrix: int, target: bool) -> bool:
        return source or target

    @staticmethod
    def rank_inf_comap(source: bool, matrix: int, target: bool) -> bool:
        return source and target

    @staticmethod
    def rank_val(space: bool) -> Q:
        return Q(int(space))

    @staticmethod
    def rank_hom(source: bool, target: bool, matrix: int) -> bool:
        return not source or target

    @classmethod
    def rank_image(cls, source: bool, matrix: int) -> bool:
        return cls.rank_map_sup(source, matrix, False)

    def lat(self, space: bool, n: int) -> Lattice:
        return self.place.basePow if space else self.place.ball(n)

    def truncatedIndex(self, matrix: int, space: bool, n: int) -> Q:
        place = self.place
        target = self.lat(self.rank_image(space, matrix), n)
        image = place.mapSup(self.lat(space, n), matrix, place.ball(n))
        return place.val(target) - place.val(image)


def realize_prefix(steps: Iterable[int | Q]) -> BareIntegralStructure:
    """Keep exact atoms through the prefix and put the remaining mass at its cutoff."""
    values = checked_steps(steps)
    masses = (1 - values[0], *(left - right for left, right in zip(values, values[1:])), values[-1])
    return BareIntegralStructure(BarePlaceModule(tuple(Atom(j, mass) for j, mass in enumerate(masses))))


def check_modularity(place: BarePlaceModule, a: Lattice, matrix: int, b: Lattice) -> None:
    require(place.val(place.mapSup(a, matrix, b)) + place.val(place.infComap(a, matrix, b))
            == place.val(a) + place.val(b), "relative image/preimage modularity", ErrorCode.MODULARITY_VIOLATION)


def check_val_twist(place: BarePlaceModule, a: Lattice, shift: int) -> None:
    require(place.val(place.twist(a, shift)) == place.val(a) - shift,
            "valuation translation", ErrorCode.VAL_TWIST_DRIFT)


def check_ray(place: BarePlaceModule, ray: Callable[[int], Lattice], k: int, n: int, ell: int) -> None:
    cut = place.infComap(place.basePow, IDENTITY, place.twist(ray(k + n + ell), -k))
    require(place.mapSup(cut, IDENTITY, place.ball(n)) == ray(n),
            f"IsRay failed at {(k, n, ell)}", ErrorCode.BROKEN_ISRAY)


def check_saturation(model: BareIntegralStructure, matrix: int, space: bool,
                     indices: tuple[Q, ...], n: int, m: int) -> None:
    place = model.place
    image = place.mapSup(model.lat(space, m), matrix, place.ball(m))
    target = model.lat(model.rank_image(space, matrix), m)
    ball = place.ball(n)
    filled = place.infComap(image, IDENTITY, ball) == place.infComap(target, IDENTITY, ball)
    require((indices[m] == indices[n]) == filled, "Core saturation equivalence",
            ErrorCode.BROKEN_SATURATION)
    if n + 1 < len(indices) and indices[n + 1] == indices[n]:
        require(indices[m] == indices[n], "zero step did not persist", ErrorCode.BROKEN_SATURATION)


def check_index(observed: Q, expected: Q) -> None:
    require(exact(observed) == exact(expected), "index does not match the profile sum",
            ErrorCode.INDEX_MISMATCH)


def verify_axioms(model: BareIntegralStructure, frames: Frames, name: str) -> None:
    place = model.place
    objects = (place.basePow, place.ball(-2), place.ball(3),
               tuple((atom.depth % 5) - 2 for atom in place.active))
    axiom = ErrorCode.CORE_AXIOM_VIOLATION

    require(place.val(place.basePow) == 0, "val_basePow", axiom)
    require(place.hom(place.ball(1), place.basePow), "twist_basePow_le", axiom)
    frames.mark("axiom", name, "base")

    for r, s, t in product(MATRICES, repeat=3):
        comp = place.compMat
        require(comp(IDENTITY, t) == t and comp(t, IDENTITY) == t, "matrix identities", axiom)
        require(comp(comp(r, s), t) == comp(r, comp(s, t)), "matrix associativity", axiom)
        frames.mark("axiom", name, "action", r, s, t)

    for i, a in enumerate(objects):
        require(place.hom(a, a) and place.twist(a, 0) == a, "one_mem / twist_zero", axiom)
        for shift, other in product(SHIFTS, repeat=2):
            check_val_twist(place, a, shift)
            require(place.twist(a, shift + other) == place.twist(place.twist(a, other), shift),
                    "twist_add", axiom)
            frames.mark("axiom", name, "twist", i, shift, other)

    for (i, a), (j, b), t in product(enumerate(objects), enumerate(objects), MATRICES):
        check_modularity(place, a, t, b)
        if place.hom(a, b):
            require(place.val(a) <= place.val(b), "val_mono", axiom)
            require(place.val(a) != place.val(b) or a == b, "eq_of_val_le", axiom)
        for shift in SHIFTS:
            require(place.hom(place.twist(a, shift), place.twist(b, shift), t) == place.hom(a, b, t),
                    "twist_hom", axiom)
        frames.mark("axiom", name, "pair", i, j, t)

        for (z, c), s in product(enumerate(objects), MATRICES):
            st = place.compMat(s, t)
            ts = place.compMat(t, s)
            if place.hom(a, b, t) and place.hom(b, c, s):
                require(place.hom(a, c, st), "mul_mem", axiom)
            require(place.hom(place.mapSup(a, t, b), c, s) ==
                    (place.hom(a, c, st) and place.hom(b, c, s)), "mem_mapSup", axiom)
            require(place.hom(c, place.infComap(a, t, b), s) ==
                    (place.hom(c, a, s) and place.hom(c, b, ts)), "mem_infComap", axiom)
            frames.mark("axiom", name, "triple", i, j, t, z, s)

    for source, target, matrix, n in product((False, True), (False, True), MATRICES, range(RAY_WIDTH)):
        if model.integral(matrix) and model.rank_hom(source, target, matrix):
            require(place.hom(model.lat(source, n), model.lat(target, n), matrix), "isLax", axiom)
        require(place.val(model.lat(source, n)) == n * (model.rank_val(source) - 1), "val_lat", axiom)
        frames.mark("axiom", name, "integral", source, target, matrix, n)

    for a, b, c in product((False, True), repeat=3):
        # The shared rank model is the two-element chain and every matrix acts as identity.
        hom, val = model.rank_hom, model.rank_val
        join = model.rank_map_sup(a, 1, b)
        meet = model.rank_inf_comap(a, 1, b)
        require(hom(a, a, IDENTITY) and hom(False, a, IDENTITY) and hom(a, True, IDENTITY),
                "rank identity and bounds", axiom)
        require(val(False) == 0 and val(True) == 1, "rank normalization", axiom)
        require(not (hom(a, b, 1) and hom(b, c, 2)) or hom(a, c, 3), "rank composition", axiom)
        require(hom(join, c, 2) == (hom(a, c, 3) and hom(b, c, 2)), "rank join", axiom)
        require(hom(c, meet, 2) == (hom(c, a, 2) and hom(c, b, 3)), "rank meet", axiom)
        require(val(join) + val(meet) == val(a) + val(b), "rank modularity", axiom)
        if hom(a, b, IDENTITY):
            require(val(a) <= val(b) and (val(a) != val(b) or a == b), "strict rank valuation", axiom)
        frames.mark("axiom", name, "rank", a, b, c)


@dataclass(frozen=True)
class ProfileEvidence:
    indices: tuple[Q, ...]
    steps: tuple[Q, ...]
    ray_triples: int


def kernel_step(model: BareIntegralStructure, matrix: int, space: bool, n: int) -> tuple[Lattice, Q]:
    """Compute the Core depth-increment identity at one additional digit."""
    place = model.place
    solutions = place.infComap(model.lat(space, n + 1), matrix, place.ball(n + 1))
    reduced = place.mapSup(solutions, IDENTITY, place.ball(1))
    kernel = model.rank_inf_comap(space, matrix, False)
    return reduced, place.val(reduced) - place.val(model.lat(kernel, 1))


def verify_profile(profile: Profile, frames: Frames, name: str,
                   model: BareIntegralStructure | None = None) -> ProfileEvidence:
    # Include the step at depth DEPTH for the last concavity comparison.
    steps = checked_steps(profile.prefix(DEPTH + 1))
    model = model if model is not None else realize_prefix(steps)
    place = model.place
    verify_axioms(model, frames, name)
    for k, n, ell in product(range(RAY_WIDTH), repeat=3):
        check_ray(place, lambda d: model.lat(False, d), k, n, ell)
        check_ray(place, lambda d: model.lat(True, d), k, n, ell)
        frames.mark("ray", name, k, n, ell)

    indices = tuple(model.truncatedIndex(T_GEN, True, n) for n in range(DEPTH + 2))
    expected = Q(0)
    for n, step in enumerate((*steps, Q(0))):
        check_index(indices[n], expected)
        if n <= DEPTH:
            check_index(profile.index(n), expected)
        expected += step
        frames.mark("index", name, n)

    observed = tuple(right - left for left, right in zip(indices, indices[1:]))
    for n, (left, right) in enumerate(zip(observed, observed[1:])):
        require(0 <= right <= left <= 1, "lattice-derived steps violate concavity",
                ErrorCode.NON_CONCAVE_PROFILE)
        for matrix, space in product(MATRICES, (False, True)):
            here = model.truncatedIndex(matrix, space, n)
            following = model.truncatedIndex(matrix, space, n + 1)
            later = model.truncatedIndex(matrix, space, n + 2)
            reduced, step = kernel_step(model, matrix, space, n)
            deeper, next_step = kernel_step(model, matrix, space, n + 1)
            require((step, next_step) == (following - here, later - following),
                    "Core kernel index identity", ErrorCode.INDEX_MISMATCH)
            require(place.hom(deeper, reduced) and 0 <= next_step <= step <= model.rank_val(model.rank_image(space, matrix)),
                    "Core one-step window or concavity", ErrorCode.NON_CONCAVE_PROFILE)
        frames.mark("concavity", name, n)

    for n in range(DEPTH + 2):
        for m in range(n, DEPTH + 2):
            check_saturation(model, T_GEN, True, indices, n, m)
            frames.mark("saturation", name, n, m)
    frames.mark("profile", name)
    return ProfileEvidence(indices, observed, RAY_WIDTH**3)


@cache
def delta_factorial(n: int) -> Q:
    return Q(1, factorial(n + 1))


GEOMETRIC = Profile("geometric", lambda n: Q(1, 2**(n + 1)))
TELESCOPING = Profile("telescoping", lambda n: Q(1, (n + 1) * (n + 2)))
FACTORIAL = Profile("factorial", delta_factorial)
SMITH_SCALAR = finite_profile("smith_scalar", (1, 0))
SMITH_ROTATED = finite_profile("smith_rotated", (Q(1, 2), Q(1, 2), 0))
ZERO = finite_profile("zero", (0,))
RATIONAL_STEPS = finite_profile("rational_steps", (Q(3, 4), Q(2, 5), Q(1, 9), 0))
PROFILES = (SMITH_SCALAR, SMITH_ROTATED, ZERO, RATIONAL_STEPS, GEOMETRIC, TELESCOPING, FACTORIAL)


@dataclass(frozen=True)
class WeightedPlace:
    weight: Q
    local: BareIntegralStructure

    def __post_init__(self) -> None:
        object.__setattr__(self, "weight", exact(self.weight))
        require(self.weight > 0, "a WeightedPlace needs positive weight", ErrorCode.INVALID_INPUT)


def weighted_indices(places: tuple[WeightedPlace, ...], depths: Iterable[int]) -> tuple[Q, ...]:
    require(all(p.local.integral(T_GEN) for p in places), "matrix not integral at every place",
            ErrorCode.INVALID_INPUT)
    return tuple(sum((p.weight * p.local.truncatedIndex(T_GEN, True, n) for p in places), Q(0))
                 for n in depths)


SMITH_MATRICES = (((5, 0), (0, 5)), ((3, -4), (4, 3)))
SMITH_EXPECTED = ((Q(0), Q(2), Q(2), Q(2)), (Q(0), Q(1), Q(2), Q(2)))


def smith_exponents(matrix: tuple[tuple[int, int], tuple[int, int]], prime: int) -> tuple[int, int]:
    (a, b), (c, d) = matrix
    first, det = gcd(a, b, c, d), abs(a * d - b * c)
    require(first > 0 and det > 0 and prime > 1, "invalid Smith input", ErrorCode.BAD_POSITIVE_CONTROL)

    def valuation(value: int) -> int:
        exp = 0
        while value % prime == 0:
            value //= prime
            exp += 1
        return exp

    return valuation(first), valuation(det // first)


def smith_places() -> tuple[tuple[WeightedPlace, ...], ...]:
    exponents = tuple(smith_exponents(matrix, 5) for matrix in SMITH_MATRICES)
    require(exponents == ((1, 1), (0, 2)), "incorrect Smith exponents", ErrorCode.BAD_POSITIVE_CONTROL)
    # Split 2 into unequal positive weights at the equal-exponent places.
    weights = ((Q(1, 2), Q(3, 2)), (Q(1), Q(1)))
    return tuple(tuple(WeightedPlace(weight, realize_prefix((1,) * exponent + (0,)))
                       for weight, exponent in zip(row_weights, row, strict=True))
                 for row_weights, row in zip(weights, exponents, strict=True))


def check_smith(places: tuple[tuple[WeightedPlace, ...], ...], frames: Frames | None = None,
                label: str = "base") -> tuple[tuple[Q, ...], ...]:
    observed = tuple(weighted_indices(case, range(4)) for case in places)
    require(observed == SMITH_EXPECTED, "Smith separation or saturation failed", ErrorCode.BAD_POSITIVE_CONTROL)
    for case, (matrix, profile, indices) in enumerate(zip(SMITH_MATRICES, PROFILES[:2], observed, strict=True)):
        (a, b), (c, d) = matrix
        require((a*a+c*c, a*b+c*d, b*b+d*d, a*d-b*c) == (25, 0, 25, 25),
                "Smith matrices must have Gram 25I and determinant 25", ErrorCode.BAD_POSITIVE_CONTROL)
        for n, index in enumerate(indices):
            check_index(2 * profile.index(n), index)
            if frames is not None:
                frames.mark("smith", label, case, n)
    return observed


@cache
def fact_sum(n: int) -> int:
    """The numerator of I_n when the denominator is n!."""
    return sum(factorial(n) // factorial(j) for j in range(1, n + 1))


@cache
def factorial_index(n: int) -> Q:
    return Q(fact_sum(n), factorial(n))


def check_tail_bound(n: int, k: int, upper: Q) -> None:
    require(integer(n) >= 2 and integer(k) >= 0, "invalid Fourier tail range", ErrorCode.FOURIER_BOUND_BREACH)
    require(exact(upper) == Q(n * fact_sum(n) + 1, n * factorial(n)),
            "incorrect tightened upper bound", ErrorCode.FOURIER_BOUND_BREACH)
    # Each summand is bounded by the difference of consecutive reciprocal factorials divided by n.
    if k:
        previous, current = factorial(n + k - 1), factorial(n + k)
        require(n * previous <= current - previous, "tail summand does not telescope",
                ErrorCode.FOURIER_BOUND_BREACH)
    require(n * fact_sum(n + k) * factorial(n) <= (n * fact_sum(n) + 1) * factorial(n + k),
            "integer Fourier tail inequality", ErrorCode.FOURIER_BOUND_BREACH)


@dataclass(frozen=True)
class FourierWitness:
    candidate: Q
    n: int
    exceeding_index: Q | None
    tighter_bound: Q | None


def refute_rational_lub(profile: Profile, r: Q) -> FourierWitness:
    # The Fourier argument depends on the factorial law, not a finite prefix or the label.
    require(profile is FACTORIAL, "Fourier argument requires the factorial profile",
            ErrorCode.CLAIM_WITNESS_MISMATCH)
    r = exact(r)
    n = max(r.denominator, 2)
    following = factorial_index(n + 1)
    if r < following:
        return FourierWitness(r, n, following, None)
    prefix, unit = factorial_index(n), Q(1, factorial(n))
    bound = prefix + unit / n
    require((r / unit).denominator == 1 and (prefix / unit).denominator == 1
            and r >= prefix + unit and bound < r, "Fourier denominator spacing",
            ErrorCode.FOURIER_BOUND_BREACH)
    return FourierWitness(r, n, None, bound)


def verify_fourier(profile: Profile, frames: Frames) -> dict[str, int]:
    values = tuple(profile.index(m) for m in range(DEPTH + 1))
    counts: Counter[str] = Counter()
    for m, value in enumerate(values):
        require(value == factorial_index(m), "factorial lattice and integer numerator disagree",
                ErrorCode.FOURIER_BOUND_BREACH)
        frames.mark("fourier_index", m)
    for q in range(1, DENOMINATOR + 1):
        for p in range(3 * q + 1):
            if gcd(p, q) != 1:
                continue
            witness = refute_rational_lub(profile, Q(p, q))
            upper = witness.tighter_bound
            if upper is None:
                require(witness.candidate < values[witness.n + 1] == witness.exceeding_index,
                        "candidate survived its exceeding index", ErrorCode.FOURIER_BOUND_BREACH)
                counts["exceeding_index"] += 1
            else:
                for m, value in enumerate(values):
                    require(value <= upper, "tightened bound missed an index",
                            ErrorCode.FOURIER_BOUND_BREACH)
                    frames.mark("fourier_upper", p, q, m)
                for k in range(DEPTH + 1):
                    check_tail_bound(witness.n, k, upper)
                    frames.mark("fourier_tail", p, q, k)
                counts["tighter_bound"] += 1
            frames.mark("fourier_probe", p, q)
    return dict(sorted(counts.items()))


class Claim(str, Enum):
    IRRATIONAL_SUPREMUM = "irrational_supremum"
    RATIONAL_LUB_EXISTS = "rational_lub_exists"
    UNIFORM_HEIGHT_BUDGET = "uniform_height_budget"


@dataclass(frozen=True)
class RationalLubWitness:
    profile: Profile
    lub: Q

    def verify(self, frames: Frames) -> None:
        lub = exact(self.lub)
        profile = self.profile
        require(profile in PROFILES and profile is not FACTORIAL,
                "profile lacks the claimed rational least upper bound", ErrorCode.CLAIM_WITNESS_MISMATCH)
        if profile.support is not None:
            expected = sum(profile.prefix(profile.support), Q(0))
            require(lub == expected == profile.index(profile.support), "finite plateau is not the claimed LUB",
                    ErrorCode.BAD_POSITIVE_CONTROL)
        else:
            require(lub == 1, "wrong rational limit", ErrorCode.BAD_POSITIVE_CONTROL)

        for n in range(DEPTH + 1):
            if profile is GEOMETRIC:
                remainder = Q(1, 2**n)
            elif profile is TELESCOPING:
                remainder = Q(1, n + 1)
            else:
                remainder = lub - sum(profile.prefix(n), Q(0))
            require(remainder >= 0 and profile.index(n) == lub - remainder, "rational LUB identity",
                    ErrorCode.BAD_POSITIVE_CONTROL)
            if profile.support is None and n > 0:
                # Any competitor u < 1 has 1-u >= 1/q. At n=q both remainders are < 1/q.
                require(remainder <= Q(1, n + 1) < Q(1, n),
                        "rational LUB cofinality", ErrorCode.BAD_POSITIVE_CONTROL)
            frames.mark("rational_lub", profile.name, n)


@dataclass(frozen=True)
class HeightBudgetWitness:
    profile: Profile
    budget: Q

    def verify(self, frames: Frames) -> None:
        budget = exact(self.budget)
        require(self.profile is FACTORIAL, "no uniform certificate for this profile",
                ErrorCode.CLAIM_WITNESS_MISMATCH)
        upper = factorial_index(2) + Q(1, 2 * factorial(2))
        require(upper <= budget, "budget is below the Fourier tail certificate",
                ErrorCode.INVALID_HEIGHT_BUDGET)
        for n in range(DEPTH + 1):
            check_tail_bound(2, n, upper)
            require(self.profile.index(n) <= budget, "height budget exceeded", ErrorCode.INVALID_HEIGHT_BUDGET)
            frames.mark("height", n)


@dataclass(frozen=True)
class FactorialObstructionWitness:
    profile: Profile

    def verify(self, frames: Frames) -> dict[str, int]:
        require(self.profile is FACTORIAL, "obstruction needs the factorial law",
                ErrorCode.CLAIM_WITNESS_MISMATCH)
        return verify_fourier(self.profile, frames)


def verify_claim(claim: Claim, witness: RationalLubWitness | HeightBudgetWitness | FactorialObstructionWitness,
                 frames: Frames) -> dict[str, int] | None:
    supported = {
        RationalLubWitness: Claim.RATIONAL_LUB_EXISTS,
        HeightBudgetWitness: Claim.UNIFORM_HEIGHT_BUDGET,
        FactorialObstructionWitness: Claim.IRRATIONAL_SUPREMUM,
    }
    witnessed = supported.get(type(witness))
    require(witnessed is not None, "unknown witness class", ErrorCode.CLAIM_WITNESS_MISMATCH)
    evidence = witness.verify(frames)
    require(witnessed is claim, f"{witnessed.value} does not support {claim.value}",
            ErrorCode.CLAIM_WITNESS_MISMATCH)
    return evidence


def verify_baseline(frames: Frames) -> dict:
    evidence = {profile.name: verify_profile(profile, frames, profile.name) for profile in PROFILES}
    smith = check_smith(smith_places(), frames)
    for profile, lub in ((SMITH_SCALAR, Q(1)), (SMITH_ROTATED, Q(1)),
                         (GEOMETRIC, Q(1)), (TELESCOPING, Q(1))):
        verify_claim(Claim.RATIONAL_LUB_EXISTS, RationalLubWitness(profile, lub), frames)
    verify_claim(Claim.UNIFORM_HEIGHT_BUDGET, HeightBudgetWitness(FACTORIAL, Q(2)), frames)
    fourier = verify_claim(Claim.IRRATIONAL_SUPREMUM, FactorialObstructionWitness(FACTORIAL), frames)
    pins = verify_upstream()
    for name in pins:
        frames.mark("upstream", name)
    return {"profiles": evidence, "smith": smith, "fourier": fourier, "pins": pins}


def baseline_report(results: dict) -> dict:
    return {
        "profiles": list(results["profiles"]),
        "smith_indices": [[int(n) for n in row] for row in results["smith"]],
        "fourier_branches": results["fourier"],
        "upstream_core_pins": len(results["pins"]),
        "status": "PASS",
    }


if __name__ == "__main__":
    try:
        frames = Frames()
        report = baseline_report(verify_baseline(frames))
        report["frame_counts"] = frames.counts()
        print(json.dumps(report, indent=2, sort_keys=True))
    except VerificationError as error:
        sys.exit(str(error))
