#!/usr/bin/env python3
"""Build the F0-C verdict from trusted evidence and grade it with the local harness."""

from __future__ import annotations

from dataclasses import replace
from fractions import Fraction as Q
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE))

import f0c_exact_verifier as exact
from f0c_exact_verifier import ErrorCode as Code, VerificationError, require

VENDOR = HERE / "vendor"
HELPERS = VENDOR / "counterfactual_harness"
HELPER_PINS = {
    "LICENSE": "08170992e0525ef66b8f9135cc81427ca0b667ef0ebb0f5ed34f40c31a36baf8",
    "__init__.py": "2595cdbd941fa1d191ee408e3d1a85e3c1916f6dc08dd6f894b22b9a0621dbb1",
    "__main__.py": "02b98e10eb345412a62def3e9b692e7f9a5f7079005effec5a3db986ec359e80",
    "atif.py": "1ed7386066b97f5e9137e5a5c0bb073a75501dd6a8e3e35ef787303735bf64b0",
    "cli.py": "7facbedfaaf050adfc26129c6268b046e8e275eca8d79ec8a1de047b70eaed5d",
    "core.py": "4180e2d0267758d22a83051a373b785301ee77bf2fc3257d3facc8a05e45cb8a",
    "gates.py": "d80f751180467fa43bb89ee1080bf32c1f3198518365894905f0d67e28bf011d",
    "perturb.py": "ea345c7cc5b16719ea3a7470338837628a5e7f47f495127bb8523c63ec1d3604",
    "prereq_dag.py": "af7e21443e2cc61d67271412d86a58e415d3f4695e84e37a929a6b27444b5bcd",
    "sandbox.py": "20872ac1261791eaa412466b9e80b46da4608bf46b1d1c4f946d568a43f1fbfb",
    "selftest.py": "b8ed24f13f413e733971c776adba28dffe84902250488cf65973af8bf7f5b18a",
}
VERDICT = HERE / "verdict_f0c_spectrum.json"
EPS = Q(1, 20)
DECOY_RATIO = Q(1, 10)
PERTURBATIONS = (
    "positive_weight_rescaling",
    "active_component_permutation",
    "zero_weight_padding",
    "finite_place_order_reversal",
)
SLICE_IDS = (
    "concavity_universal",
    "finite_support_realization",
    "infinite_tail_realization",
    "fourier_lub_refutation",
    "upstream_core_pinning",
)

# Fixed frame contract for the registered seven baseline and seven perturbation models.
EXPECTED_FRAMES = {
    "axiom": 18774,
    "concavity": 420,
    "decoy": 5,
    "equivariance": 4,
    "fourier_index": 31,
    "fourier_probe": 601,
    "fourier_tail": 7967,
    "fourier_upper": 7967,
    "height": 31,
    "index": 448,
    "positive_control": 3,
    "profile": 14,
    "rational_lub": 124,
    "ray": 1750,
    "saturation": 7392,
    "smith": 16,
    "upstream": 8,
}
EXPECTED_FOURIER = {"exceeding_index": 344, "tighter_bound": 257}


def verify_helpers(root: Path = HELPERS) -> tuple[str, ...]:
    return exact.verify_pins(root, HELPER_PINS, Code.HELPER_DIGEST_DRIFT)


def load_harness():
    verify_helpers()
    sys.path.insert(0, str(VENDOR))
    try:
        import counterfactual_harness as harness
    finally:
        sys.path.pop(0)
    require(Path(harness.__file__).resolve() == HELPERS / "__init__.py",
            "counterfactual harness import did not resolve to the pinned package", Code.HELPER_DIGEST_DRIFT)
    return harness


def decoy_scores(frames: exact.Frames) -> dict[str, Q]:
    cases = (
        ("non_concave", Code.NON_CONCAVE_PROFILE, lambda: exact.realize_prefix((Q(1, 3), Q(1, 2)))),
        ("negative_step", Code.NEGATIVE_STEP, lambda: exact.realize_prefix((Q(1, 2), -Q(1, 3)))),
        ("ceiling_violation", Code.CEILING_EXCEEDED, lambda: exact.realize_prefix((Q(3, 2), 0))),
        ("finite_rational_lub", Code.CLAIM_WITNESS_MISMATCH,
         lambda: exact.refute_rational_lub(exact.SMITH_ROTATED, Q(1))),
        ("geometric_rational_lub", Code.CLAIM_WITNESS_MISMATCH,
         lambda: exact.refute_rational_lub(exact.GEOMETRIC, Q(1))),
    )
    scores = {}
    for name, code, evaluate in cases:
        try:
            evaluate()
        except VerificationError as error:
            require(error.code is code, f"{name} rejected for {error.code.value}", Code.DECOY_SURVIVED)
            scores[name] = Q(0)
        else:
            scores[name] = Q(1)
        frames.mark("decoy", name)
    return scores


def check_changed(before: object, after: object, label: str) -> None:
    require(before != after, f"{label} left the representation unchanged",
            Code.MISSING_EQUIVARIANCE_PERTURB)


def equivariance_scores(baseline: dict, frames: exact.Frames) -> dict[str, Q]:
    profile = exact.FACTORIAL
    model = exact.realize_prefix(profile.prefix(exact.DEPTH + 1))
    atoms = model.place.atoms
    reversed_active = iter(reversed(model.place.active))
    permutations = {
        "positive_weight_rescaling": tuple(replace(atom, weight=7 * atom.weight) for atom in atoms),
        "active_component_permutation": tuple(next(reversed_active) if atom.weight else atom
                                              for atom in atoms),
        "zero_weight_padding": atoms + (exact.Atom(exact.DEPTH + 100, Q(0)),),
    }
    scores = {}
    for name, transformed in permutations.items():
        if name == "active_component_permutation":
            active = tuple(atom for atom in transformed if atom.weight)
            check_changed(model.place.active, active, name)
            require(set(model.place.active) == set(active),
                    "active permutation changed the atoms", Code.MISSING_EQUIVARIANCE_PERTURB)
        check_changed(atoms, transformed, name)
        perturbed = replace(model, place=exact.BarePlaceModule(transformed))
        observed = exact.verify_profile(profile, frames, name, perturbed)
        scores[name] = Q(observed == baseline["profiles"][profile.name])
        frames.mark("equivariance", name)

    name = "finite_place_order_reversal"
    places = exact.smith_places()
    reversed_places = tuple(tuple(reversed(case)) for case in places)
    for case, (original, transformed) in enumerate(zip(places, reversed_places, strict=True)):
        check_changed(original, transformed, name)
        exponents = exact.smith_exponents(exact.SMITH_MATRICES[case], 5)
        for i, (place, exponent) in enumerate(zip(transformed, reversed(exponents), strict=True)):
            pure = exact.finite_profile(f"smith_place_{case}_{i}", (1,) * exponent + (0,))
            exact.verify_profile(pure, frames, f"{name}_{case}_{i}", place.local)
    observed = exact.check_smith(reversed_places, frames, name)
    depths = range(exact.DEPTH + 2)
    all_depths = all(exact.weighted_indices(original, depths) == exact.weighted_indices(transformed, depths)
                     for original, transformed in zip(places, reversed_places, strict=True))
    scores[name] = Q(observed == baseline["smith"] and all_depths)
    frames.mark("equivariance", name)
    return scores


def control_scores(baseline: dict, frames: exact.Frames) -> dict[str, Q]:
    scores = {
        "smith_depth_one": Q(tuple(row[1] for row in baseline["smith"]) == (2, 1)),
        "geometric_exact": Q(baseline["profiles"][exact.GEOMETRIC.name].steps ==
                             exact.GEOMETRIC.prefix(exact.DEPTH + 1)),
        "factorial_fourier": Q(baseline["fourier"] == EXPECTED_FOURIER),
    }
    for name in scores:
        frames.mark("positive_control", name)
    return scores


def verify_frame_counts(actual: dict[str, int]) -> None:
    require(all(type(count) is int for count in actual.values()), "frame counts must be integers",
            Code.DROPPED_FRAME)
    changed = {name: (EXPECTED_FRAMES.get(name), actual.get(name))
               for name in sorted(EXPECTED_FRAMES.keys() | actual.keys())
               if EXPECTED_FRAMES.get(name) != actual.get(name)}
    require(not changed, f"expected and actual frame counts differ: {changed}", Code.DROPPED_FRAME)


def build_verdict(harness) -> tuple[dict, dict]:
    frames = exact.Frames()
    baseline = exact.verify_baseline(frames)
    decoys = decoy_scores(frames)
    perturbations = equivariance_scores(baseline, frames)
    controls = control_scores(baseline, frames)
    actual = frames.counts()
    verify_frame_counts(actual)
    profiles = baseline["profiles"]
    slice_raw = (
        Q(len(profiles), len(exact.PROFILES)),
        Q(sum(profile.name in profiles for profile in exact.PROFILES if profile.support is not None), 4),
        Q(sum(profile.name in profiles for profile in exact.PROFILES if profile.support is None), 3),
        Q(sum(baseline["fourier"].values()), EXPECTED_FRAMES["fourier_probe"]),
        Q(len(baseline["pins"]), 8),
    )
    decoy = max(decoys.values())
    chance = harness.chance_collapse_gate(decoy, Q(0), Q(0))
    require(chance.passed, "a decoy scored above exact chance", Code.DECOY_SURVIVED)
    verdict = {
        "schema": "counterfactual_harness.verdict.v1",
        "eps": str(EPS),
        "slices": [
            {"id": name, "raw": str(raw), "nop_floor": 0, "physical_ceiling": 1}
            for name, raw in zip(SLICE_IDS, slice_raw, strict=True)
        ],
        "gates": {
            "decoy_collapse": {"real_score": str(min(slice_raw)), "decoy_score": str(decoy),
                               "chance": 0, "max_decoy_ratio": str(DECOY_RATIO)},
            "equivariance": {"base_score": str(min(slice_raw)), "max_drop": 0,
                             "perturbed_scores": {name: str(score) for name, score in perturbations.items()},
                             "required": list(PERTURBATIONS)},
            "positive_control": {"control_score": str(min(controls.values())), "min_control": 1},
            "frame_parity": {"expected_count": sum(EXPECTED_FRAMES.values()), "actual_count": sum(actual.values())},
        },
    }
    report = exact.baseline_report(baseline)
    report.update({
        "frame_counts": actual,
        "suite_frames": sum(actual.values()),
        "helper_pins": len(HELPER_PINS),
        "decoy_scores": {name: str(score) for name, score in decoys.items()},
        "chance_collapse": chance.to_dict(),
        "perturbation_scores": {name: str(score) for name, score in perturbations.items()},
        "positive_controls": {name: str(score) for name, score in controls.items()},
    })
    return verdict, report


def grade_authored_verdict(harness, payload: dict) -> dict:
    try:
        grade = harness.grade_verdict(payload)
        gates = payload["gates"]
        equivariance = gates["equivariance"]
        decoy = gates["decoy_collapse"]
        control = gates["positive_control"]
        parity = gates["frame_parity"]
        require(tuple(equivariance["required"]) == PERTURBATIONS and
                set(equivariance["perturbed_scores"]) == set(PERTURBATIONS),
                "required perturbations are missing or altered", Code.MISSING_EQUIVARIANCE_PERTURB)
        require(harness.to_fraction(equivariance["max_drop"]) == 0, "track requires zero permitted drop",
                Code.VACUOUS_MAX_DROP)
        require(grade["gates"]["equivariance"]["passed"] and
                all(harness.to_fraction(score) == 1 for score in equivariance["perturbed_scores"].values()),
                "a perturbation changed the evidence", Code.BAD_EQUIVARIANCE)
        require(harness.to_fraction(decoy["chance"]) == 0 and
                harness.to_fraction(decoy["max_decoy_ratio"]) == DECOY_RATIO and
                harness.to_fraction(decoy["decoy_score"]) == 0 and grade["gates"]["decoy_collapse"]["passed"],
                "decoy score is above exact chance or gate failed", Code.DECOY_SURVIVED)
        require(harness.to_fraction(control["min_control"]) == 1 and
                harness.to_fraction(control["control_score"]) == 1 and grade["gates"]["positive_control"]["passed"],
                "positive control did not score one", Code.BAD_POSITIVE_CONTROL)
        require(grade["gates"]["frame_parity"]["passed"] and
                parity["expected_count"] == sum(EXPECTED_FRAMES.values()),
                "frame parity gate failed or expected count changed", Code.DROPPED_FRAME)
        require(tuple(row["id"] for row in payload["slices"]) == SLICE_IDS and
                all(harness.to_fraction(row["nop_floor"]) == 0 and
                    harness.to_fraction(row["physical_ceiling"]) == 1 for row in payload["slices"]) and
                grade["eps"] == str(EPS) and not grade["slices_above_ceiling"] and
                grade["score_is_exact"] and grade["all_gates_passed"] and
                grade["final_score"] == "1.000000000000",
                "slice schema, normalization, or grade drift", Code.INDEX_MISMATCH)
    except harness.HarnessError as error:
        code = {
            "FLOAT_FORBIDDEN": Code.FLOAT_FORBIDDEN,
            "NO_PERTURBATIONS": Code.MISSING_EQUIVARIANCE_PERTURB,
            "INVALID_THRESHOLD": Code.VACUOUS_MAX_DROP,
            "INVALID_COUNT": Code.DROPPED_FRAME,
        }.get(error.code, Code.INVALID_INPUT)
        raise VerificationError(error.message, code) from None
    return grade


def verify_shipped_verdict(harness, expected_raw: bytes, shipped_bytes: bytes | None = None) -> dict:
    raw = VERDICT.read_bytes() if shipped_bytes is None else shipped_bytes
    try:
        parsed = harness.parse_strict_json(raw, exact=True)
    except harness.HarnessError as error:
        code = Code.FLOAT_FORBIDDEN if error.code == "FLOAT_FORBIDDEN" else Code.INDEX_MISMATCH
        raise VerificationError(f"shipped verdict parse failed: {error.message}", code) from None
    grade = grade_authored_verdict(harness, parsed)
    require(raw == expected_raw, "shipped verdict bytes differ from regenerated verdict",
            Code.INDEX_MISMATCH)
    return grade


def run(harness) -> tuple[dict, dict]:
    verdict, report = build_verdict(harness)
    raw = harness.canonical_json(verdict).encode("ascii")
    report["harness"] = verify_shipped_verdict(harness, raw)
    return verdict, report


if __name__ == "__main__":
    try:
        harness = load_harness()
        print(harness.canonical_json(run(harness)[1]), end="")
    except VerificationError as error:
        sys.exit(str(error))
