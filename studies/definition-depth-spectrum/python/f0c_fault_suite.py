#!/usr/bin/env python3
"""Run kind-pinned faults and clean twins against the F0-C verification paths."""

from __future__ import annotations

import argparse
import ast
from collections import Counter
from copy import deepcopy
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import re
from string import punctuation
import subprocess
import sys
from tempfile import TemporaryDirectory
from typing import Callable
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE))

import f0c_exact_verifier as exact
import f0c_counterfactual_grader as grader
from f0c_exact_verifier import ErrorCode as Code, VerificationError, require

ADVERSE = re.compile(
    r"(?<!\w)(?:FALSIFIED|FAIL(?:ED)?|REFUTED|DISPROVE[DN]|INCORRECT|NOT[_ ]SHOWN|"
    r"NOT\s+(?:\*+\s*)?(?:YET\s+)?(?:\*+\s*)?(?:VERIFIED|PASS(?:ED)?|OK|PROVED)|"
    r"PARTIAL|FRAGILE|VIOLATED|UNKNOWN|PENDING|REJECTED|BROKEN|INVALID|UNVERIFIED|ERROR)(?!\w)",
    re.IGNORECASE,
)
SUCCESS = re.compile(r"(?<!\w)(?:VERIFIED|PASS(?:ED)?)(?!\w)", re.IGNORECASE)
MARKDOWN_TOKEN = re.compile(r"\\[" + re.escape(punctuation) + r"]|\x60+|.")
SEPARATOR = re.compile(r":?-+:?")
HOST_PATH = re.compile(r"/" r"Users/|[A-Za-z]:\\+" r"Users\\+")
AUDIT_HEADER = "| ID | Result | Note |\n| --- | --- | --- |\n"
CLEAN_AUDIT = AUDIT_HEADER + r"| F0C | VERIFIED \| PASS | `2|1` |" + "\n"
COMPOUND_AUDIT = AUDIT_HEADER + r"| F0C | VERIFIED \| **FALSIFIED** | `PASS|REFUTED` |" + "\n"
ISSUES = (171, 172, 173, 174, 175)

EXPECTED_PYTHON_ENTRIES = frozenset({
    "README.md",
    "f0c_counterfactual_grader.py",
    "f0c_exact_verifier.py",
    "f0c_fault_suite.py",
    "vendor",
    "verdict_f0c_spectrum.json",
    "verify_all.sh",
})

PINNED_README_SHA256 = "38c63fb4808502696a0c8e5dcec1b97a82e9b93cdbbf8b6c67871211c2efff18"
PINNED_PY_README_SHA256 = "3a9548474dd27b2a0e73d9b4fba2e627d79cf5bc01c1a4fee2f1784caee62c36"
PINNED_CHECK_SIGS_SHA256 = "994cac9f44719e8f66f31f68165394152d16067adad6e9144b7510ef218a8db4"
PINNED_AXIOM_RECEIPT_SHA256 = "28d9ee9ccccc340a5564fe041eea0ca20c135b2abc63270d2696ff845069c89b"

PINNED_LEAN_FILES = {
    "CheckSignatures.lean": PINNED_CHECK_SIGS_SHA256,
    "Definition.lean": "444fdffea2341011cf695c70fe7cda4a2440750bc75bc19060b03d52a4f645e9",
    "Definition/AdelicSlope.lean": "35bdef94f91d5d11c5655de86d42f6d2f9c475abac47b2e290283c2426d3c469",
    "Definition/CatZero.lean": "b2b854d37a44ef5ee87340742edb4b1573adaee4b7ef1eaf637f727ebcac0205",
    "Definition/PiBase.lean": "586d21a011dab34e50d1c6a67aebff6aa77ed53536c01d960f8392a03538e091",
    "Definition/PlaceLattices.lean": "5b313e8585965613b259a36a1769a254350e315f96a23d01fbef063ee9e16d0e",
    "Definition/Premodule.lean": "daa3bbc8c5157308ead154d31dbadfebba2a0a654011b3b6a73ad3de389ae649",
    "Definition/ResidualEqualizer.lean": "7cc50c21b3c6850773e62eda8b15ded904cd63c825b810a207c49fbc072398aa",
    "Definition/Witnesses.lean": "5c6b379fbd558924a7b068be042ebb683c24cd93f4f763a8a3d9dcccd9d2e061",
    "DepthSpectrum.lean": "9f4cf5e9e5ce7cc602e80e6ca5b2f81ed2dc33496a415a61fa5c5f5ad98b5732",
    "DepthSpectrum/Concavity.lean": "89bbce4318e5c943ca2b9b12b794ef7847fa30f29996675549be78d6a692014b",
    "DepthSpectrum/Obstruction.lean": "73c5db2a2a31e15c357a882bb3d60d7788dc3dab9bf85ff3d3f926e4c5395f75",
    "DepthSpectrum/Realization.lean": "5ffe7bc8ff1aea46d5cd64e2cb23d86486f768c75393f92f74f9e310b32a9634",
    "depth_spectrum_axioms_receipt.txt": PINNED_AXIOM_RECEIPT_SHA256,
    "lake-manifest.json": "350db2b9709a2a4e118cb39c9426e7a53988b2c27ad0395d819c66b1f1c9b627",
    "lakefile.toml": "85ac511cd113646b249140c6be4cee5bcd16e1fae66b86239ce13d4724a5b877",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
}

EXPECTED_ZERO_AXIOM_THEOREMS = (
    "DepthSpectrum.shift_nonneg",
    "DepthSpectrum.fact_pos",
    "DepthSpectrum.dvd_fact",
    "DepthSpectrum.factSum_tail_strong",
    "DepthSpectrum.factSum_tail_bound",
    "DepthSpectrum.factSum_mono",
    "DepthSpectrum.factSum_upper",
    "DepthSpectrum.fourier_no_rat_lub_int",
)


def _is_int_literal(node: ast.AST) -> bool:
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return True
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        return _is_int_literal(node.operand)
    return False


def _is_neg_int_literal(node: ast.AST) -> bool:
    if isinstance(node, ast.Constant) and type(node.value) is int and node.value < 0:
        return True
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return isinstance(node.operand, ast.Constant) and type(node.operand.value) is int and node.operand.value > 0
    return False


def _allowed_float_guard(tree: ast.AST) -> set[int]:
    """Allow `float` only as a type-rejection guard in `isinstance(x, float)` or `type(x) is float`."""
    allowed: set[int] = set()
    for node in ast.walk(tree):
        if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
                and node.func.id == "isinstance" and len(node.args) == 2
                and isinstance(node.args[1], ast.Name) and node.args[1].id == "float"):
            allowed.add(id(node.args[1]))
        if (isinstance(node, ast.Compare) and len(node.ops) == 1
                and isinstance(node.ops[0], (ast.Is, ast.IsNot))
                and len(node.comparators) == 1
                and isinstance(node.comparators[0], ast.Name)
                and node.comparators[0].id == "float"):
            allowed.add(id(node.comparators[0]))
    return allowed


def check_python_source(source: str, *, vendor_file: str = "", filename: str = "") -> None:
    try:
        tree = ast.parse(source)
    except SyntaxError:
        raise VerificationError("invalid Python source", Code.SOURCE_HYGIENE) from None
    allowed_float_names = _allowed_float_guard(tree)
    for node in ast.walk(tree):
        require(not isinstance(node, ast.Assert), f"bare assertion on line {getattr(node, 'lineno', '?')}",
                Code.BARE_ASSERT_DETECTED)
        is_float = (vendor_file != "selftest.py" and isinstance(node, ast.Constant)
                    and type(node.value).__name__ == "float")
        # The pinned harness has type annotations and a legacy nonexact JSON branch. F0-C selects exact=True.
        is_float_name = (not vendor_file and isinstance(node, ast.Name)
                         and node.id == "float" and id(node) not in allowed_float_names)
        is_constructor = (vendor_file not in {"", "core.py"} and isinstance(node, ast.Call)
                          and isinstance(node.func, ast.Name) and node.func.id == "float")
        is_int_div = (not vendor_file and isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div)
                      and (_is_int_literal(node.left) or _is_int_literal(node.right)))
        is_neg_pow = (not vendor_file and isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow)
                      and _is_neg_int_literal(node.right))
        require(not (is_float or is_float_name or is_constructor or is_int_div or is_neg_pow),
                "binary float in Python source", Code.FLOAT_FORBIDDEN)
        if filename == "f0c_counterfactual_grader.py" and isinstance(node, ast.Attribute):
            require(node.attr not in {"write_bytes", "write_text"},
                    f"grader must be read-only (found {node.attr})", Code.SOURCE_HYGIENE)


README_REQUIRED_COUNTS = (
    ("`74` explicitly declared public theorems plus `2` audited model definitions", 1),
    ("`408` nonpartial constants", 1),
    ("45,555", 2),
    ("`601`", 2),
    ("`344` exceeding-index witnesses, `257` tighter rational upper bounds", 1),
    ("`[0, 2, 2, 2]`", 1),
    ("`[0, 1, 2, 2]`", 1),
    ("`eps = 1/20`", 1),
    ("`45/45` kind-pinned planted-fault tests across `26` error codes", 1),
    ("`45/45` faults killed, `45/45` clean twins accepted** across `26` distinct error codes", 1),
    ("`45/45` planted-fault suite", 1),
    ("telescoping_infinite_support_has_rat_lub", 2),
    ("`shift_nonneg`", 1),
    ("`fact_pos`", 1),
    ("`dvd_fact`", 1),
    ("`factSum_tail_strong`", 2),
    ("`factSum_tail_bound`", 1),
    ("`factSum_mono`", 1),
    ("`factSum_upper`", 1),
    ("`fourier_no_rat_lub_int`", 3),
    ("no rational least upper bound", 1),
    ("Fourier (1815)", 1),
    ("sufficient", 2),
    ("1.000000000000", 2),
)
PYTHON_README_REQUIRED_COUNTS = (
    ("45 faults and their clean twins across 26 error codes", 1),
    ("`[0, 2, 2, 2]`", 1),
    ("`[0, 1, 2, 2]`", 1),
    ("601 rationals", 1),
    ("`7/4 ≤ 2`", 1),
    ("without overwriting it", 1),
)
README_FORBIDDEN_MARKERS = (
    "\u2028",
    "\u2029",
    "\r",
    "NOT VERIFIED",
    "FALSIFIED",
    "disproved",
    "`77`",
)


def _check_doc_bytes(raw: bytes, counts: tuple[tuple[str, int], ...], expected_sha: str, label: str) -> None:
    require(raw.endswith(b"\n"), f"{label} missing trailing newline", Code.README_INTEGRITY_FAILED)
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise VerificationError(f"invalid utf-8 in {label}: {exc}", Code.README_INTEGRITY_FAILED) from None
    for bad in README_FORBIDDEN_MARKERS:
        require(bad not in text, f"forbidden token in {label}: {bad!r}", Code.README_INTEGRITY_FAILED)
    for marker, expected in counts:
        actual = text.count(marker)
        require(actual == expected,
                f"{label} claim {marker!r} count mismatch ({actual} != {expected})",
                Code.README_INTEGRITY_FAILED)
    digest = sha256(raw).hexdigest()
    require(digest == expected_sha, f"{label} digest mismatch ({digest} != {expected_sha})",
            Code.README_INTEGRITY_FAILED)


def check_readme_bytes(raw: bytes) -> None:
    _check_doc_bytes(raw, README_REQUIRED_COUNTS, PINNED_README_SHA256, "README")


def check_python_readme_bytes(raw: bytes) -> None:
    _check_doc_bytes(raw, PYTHON_README_REQUIRED_COUNTS, PINNED_PY_README_SHA256, "python/README")


def check_lean_inventory(lean_dir: Path | None = None) -> None:
    root = (HERE.parent / "lean") if lean_dir is None else lean_dir
    require(root.is_dir() and not root.is_symlink(),
            "missing or symlinked lean directory", Code.README_INTEGRITY_FAILED)
    if lean_dir is None:
        lake_dir = root / ".lake"
        require(not lake_dir.is_symlink(), "lean/.lake symlink forbidden", Code.README_INTEGRITY_FAILED)
        found_lean: dict[str, Path] = {}
        for item in sorted(root.rglob("*")):
            if ".lake" in item.relative_to(root).parts:
                continue
            require(not item.is_symlink(), f"symlink forbidden in lean/: {item}", Code.README_INTEGRITY_FAILED)
            if item.is_file():
                found_lean[item.relative_to(root).as_posix()] = item
        require(set(found_lean) == set(PINNED_LEAN_FILES),
                f"lean/ file inventory mismatch: {sorted(found_lean)}", Code.README_INTEGRITY_FAILED)
        for rel, expected_sha in PINNED_LEAN_FILES.items():
            actual_sha = sha256(found_lean[rel].read_bytes()).hexdigest()
            require(actual_sha == expected_sha,
                    f"lean/{rel} digest drift ({actual_sha})", Code.README_INTEGRITY_FAILED)
        vendor_root = HERE / "vendor"
        require(vendor_root.is_dir() and not vendor_root.is_symlink(),
                "missing or symlinked python/vendor directory", Code.SOURCE_HYGIENE)
        expected_vendor = {f"counterfactual_harness/{name}": digest for name, digest in grader.HELPER_PINS.items()}
        found_vendor: dict[str, Path] = {}
        for item in sorted(vendor_root.rglob("*")):
            require(not item.is_symlink(), f"symlink forbidden in python/vendor/: {item}", Code.SOURCE_HYGIENE)
            if item.is_file():
                found_vendor[item.relative_to(vendor_root).as_posix()] = item
        require(set(found_vendor) == set(expected_vendor),
                f"python/vendor/ file inventory mismatch: {sorted(found_vendor)}", Code.SOURCE_HYGIENE)
        for rel, expected_sha in expected_vendor.items():
            actual_sha = sha256(found_vendor[rel].read_bytes()).hexdigest()
            require(actual_sha == expected_sha,
                    f"python/vendor/{rel} digest drift ({actual_sha})", Code.SOURCE_HYGIENE)
    sig_path = root / "CheckSignatures.lean"
    rec_path = root / "depth_spectrum_axioms_receipt.txt"
    audit_path = root / "DepthSpectrum.lean"
    require(sig_path.is_file() and rec_path.is_file() and audit_path.is_file(),
            "missing Lean audit artifact", Code.README_INTEGRITY_FAILED)
    sig_sha = sha256(sig_path.read_bytes()).hexdigest()
    require(sig_sha == PINNED_CHECK_SIGS_SHA256,
            f"CheckSignatures.lean digest drift ({sig_sha})", Code.README_INTEGRITY_FAILED)
    rec_raw = rec_path.read_bytes()
    rec_sha = sha256(rec_raw).hexdigest()
    require(rec_sha == PINNED_AXIOM_RECEIPT_SHA256,
            f"depth_spectrum_axioms_receipt.txt digest drift ({rec_sha})", Code.README_INTEGRITY_FAILED)
    audit_src = audit_path.read_text(encoding="utf-8")
    printed = [line.strip() for line in audit_src.splitlines() if line.startswith("#print axioms ")]
    require(len(printed) == 76 and len(set(printed)) == 76,
            f"expected 76 distinct #print axioms lines, got {len(printed)} ({len(set(printed))} distinct)",
            Code.README_INTEGRITY_FAILED)
    receipt = rec_raw.decode("utf-8").splitlines()
    require(len(receipt) == 76, f"expected 76 receipt lines, got {len(receipt)}",
            Code.README_INTEGRITY_FAILED)
    require(all("sorryAx" not in line for line in receipt),
            "sorryAx present in Lean axiom receipt", Code.README_INTEGRITY_FAILED)
    zero_names = []
    for line in receipt:
        if "does not depend on any axioms" in line:
            m = re.search(r"'([^']+)' does not depend on any axioms", line)
            require(m is not None, f"unparseable zero-axiom line: {line}", Code.README_INTEGRITY_FAILED)
            zero_names.append(m.group(1))
    require(tuple(zero_names) == EXPECTED_ZERO_AXIOM_THEOREMS,
            f"zero-axiom theorem inventory mismatch: {zero_names}", Code.README_INTEGRITY_FAILED)


class _BrokenHardZeroHarness:
    """Wrapper around the real harness that disables final_score hard-zeroing on gate failure."""

    def __init__(self, inner) -> None:
        self._inner = inner

    def grade_verdict(self, payload: dict) -> dict:
        report = dict(self._inner.grade_verdict(payload))
        if not report["all_gates_passed"]:
            report["final_score"] = "1.000000000000"
        return report


def check_hard_zero(harness, verdict: dict) -> None:
    bad = deepcopy(verdict)
    bad["gates"]["equivariance"]["perturbed_scores"]["positive_weight_rescaling"] = "0"
    rep = harness.grade_verdict(bad)
    require(not rep["all_gates_passed"] and rep["final_score"] == "0.000000000000",
            f"failed gate did not hard-zero final_score ({rep['final_score']})",
            Code.HARNESS_HARD_ZERO_BROKEN)


def check_equivariance_sensitivity(baseline: dict, *, mode: str) -> None:
    target = deepcopy(baseline)
    if mode == "profiles":
        prof_name = exact.FACTORIAL.name
        orig = target["profiles"][prof_name]
        target["profiles"][prof_name] = replace(orig, indices=tuple(v + Q(1) for v in orig.indices))
        scores = grader.equivariance_scores(target, exact.Frames())
        profile_keys = ("positive_weight_rescaling", "active_component_permutation", "zero_weight_padding")
        if all(scores[k] == 0 for k in profile_keys):
            raise VerificationError("profile equivariance detected corrupted baseline", Code.BAD_EQUIVARIANCE)
        raise VerificationError("a profile equivariance perturbation was hard-coded to 1", Code.FAULT_SUITE_FAILURE)
    if mode == "smith":
        target["smith"] = tuple(tuple(v + 1 for v in row) for row in target["smith"])
        scores = grader.equivariance_scores(target, exact.Frames())
        if scores["finite_place_order_reversal"] == 0:
            raise VerificationError("place-order equivariance detected corrupted smith baseline", Code.BAD_EQUIVARIANCE)
        raise VerificationError("finite_place_order_reversal was hard-coded to 1", Code.FAULT_SUITE_FAILURE)
    scores = grader.equivariance_scores(target, exact.Frames())
    require(all(score == 1 for score in scores.values()),
            "clean equivariance failed", Code.BAD_EQUIVARIANCE)


def check_sources() -> dict[str, int]:
    entries = {p.name for p in HERE.iterdir()}
    require(entries == EXPECTED_PYTHON_ENTRIES,
            f"unexpected python/ entries: {sorted(entries ^ EXPECTED_PYTHON_ENTRIES)}",
            Code.SOURCE_HYGIENE)
    authored = sorted(path for path in HERE.iterdir() if path.suffix in {".py", ".sh", ".md", ".json"})
    vendored = sorted(grader.HELPERS / name for name in grader.HELPER_PINS)
    for path in authored + vendored:
        raw = path.read_bytes()
        source = raw.decode("utf-8")
        require(b"\r" not in raw and raw.endswith(b"\n"),
                f"{path.name} must use LF lines", Code.SOURCE_HYGIENE)
        require(HOST_PATH.search(source) is None, f"host path in {path.name}", Code.SOURCE_HYGIENE)
        if path.suffix == ".py":
            check_python_source(source,
                                vendor_file=path.name if path.parent == grader.HELPERS else "",
                                filename=path.name)
    return {"python_files": sum(path.suffix == ".py" for path in authored + vendored),
            "files": len(authored) + len(vendored)}


def markdown_cells(line: str) -> tuple[str, ...]:
    """Split table cells outside code spans and unescape Markdown punctuation."""
    source = line.strip()
    has_left_edge = source.startswith("|")
    if has_left_edge:
        source = source[1:]
    cells, field = [], []
    code_run = 0
    for token in MARKDOWN_TOKEN.findall(source):
        if token.startswith("`"):
            if not code_run:
                code_run = len(token)
            elif code_run == len(token):
                code_run = 0
        if token == "|" and not code_run:
            cells.append("".join(field).strip())
            field.clear()
        else:
            field.append(token[1:] if token.startswith("\\") and len(token) == 2 else token)
    if not (cells or has_left_edge):
        return ()
    if field or not source.endswith("|"):
        cells.append("".join(field).strip())
    return tuple(cells)


@dataclass(frozen=True)
class AuditRow:
    line: int
    claim_id: str
    cells: tuple[str, ...]
    adverse: tuple[str, ...]


def audit_rows(text: str) -> tuple[AuditRow, ...]:
    rows = []
    for number, line in enumerate(text.splitlines(), 1):
        cells = markdown_cells(line)
        if not cells:
            prose_adverse = tuple(match.group().upper() for match in ADVERSE.finditer(line))
            require(not prose_adverse,
                    f"adverse audit verdict in prose on line {number}: {', '.join(prose_adverse)}",
                    Code.COMPOUND_FALSIFIED_AUDIT_PARSE)
            continue
        if all(SEPARATOR.fullmatch(cell) for cell in cells):
            continue
        adverse = tuple(match.group().upper() for cell in cells for match in ADVERSE.finditer(cell))
        claim_id = cells[0].strip("` *")
        if claim_id.casefold() in {"id", "audit id", "claim id", "audit"} and not adverse:
            continue
        rows.append(AuditRow(number, claim_id, cells, adverse))
    require(bool(rows), "no audit records", Code.CS33_NO_INPUT)
    return tuple(rows)


def accept_audit(text: str) -> tuple[AuditRow, ...]:
    rows = audit_rows(text)
    for row in rows:
        require(not row.adverse, f"adverse audit verdict on line {row.line}: {', '.join(row.adverse)}",
                Code.COMPOUND_FALSIFIED_AUDIT_PARSE)
        require(bool(row.claim_id) and any(SUCCESS.search(cell) for cell in row.cells[1:]),
                f"missing claim or successful verdict on line {row.line}", Code.COMPOUND_FALSIFIED_AUDIT_PARSE)
    return rows


def audit_cli(text: str, expected_exit: int, code: Code | None) -> None:
    mode = ["-I", "-B"]
    if sys.flags.optimize:
        mode.append("-" + "O" * sys.flags.optimize)
    if "error" in sys.warnoptions:
        mode.extend(("-W", "error"))
    child = subprocess.run(
        [sys.executable, *mode, str(Path(__file__).resolve()), "--audit"],
        input=text.encode("utf-8"), capture_output=True, check=False,
    )
    if code is None:
        expected = f"PASS {len(accept_audit(text))} audit rows\n".encode("ascii")
        accepted = child.stdout == expected and not child.stderr
    else:
        accepted = not child.stdout and child.stderr.startswith(code.value.encode("ascii") + b":")
    require(child.returncode == expected_exit and accepted, "audit CLI exit or stream mismatch",
            Code.FAULT_SUITE_FAILURE)


def check_audit_case(text: str, code: Code | None) -> None:
    exit_code = 0 if code is None else 2 if code is Code.CS33_NO_INPUT else 1
    audit_cli(text, exit_code, code)
    accept_audit(text)


def check_compound_audit() -> None:
    rows = audit_rows(COMPOUND_AUDIT)
    require(len(rows) == 1 and rows[0].adverse == ("FALSIFIED", "REFUTED") and len(rows[0].cells) == 3,
            "compound audit parser lost a cell or adverse status", Code.FAULT_SUITE_FAILURE)
    check_audit_case(COMPOUND_AUDIT, Code.COMPOUND_FALSIFIED_AUDIT_PARSE)


def check_escaped_adverse() -> None:
    audit = AUDIT_HEADER + r"| | PASS | NOT\_SHOWN |" + "\n"
    row, = audit_rows(audit)
    require(row.adverse == ("NOT_SHOWN",) and not row.claim_id,
            "audit parser lost an escaped status or empty claim ID", Code.FAULT_SUITE_FAILURE)
    check_audit_case(audit, Code.COMPOUND_FALSIFIED_AUDIT_PARSE)


def check_negative_prose_audit() -> None:
    for bad in (
        AUDIT_HEADER + "| F0C | NOT VERIFIED | check |\n",
        AUDIT_HEADER + "| F0C | NOT YET VERIFIED | check |\n",
        AUDIT_HEADER + "| F0C | NOT **VERIFIED** | check |\n",
        AUDIT_HEADER + "| F0C | VERIFIED | disproven |\n",
        AUDIT_HEADER + "| F0C | VERIFIED | incorrect |\n",
        CLEAN_AUDIT + "Note: FALSIFIED in prose.\n",
    ):
        try:
            check_audit_case(bad, Code.COMPOUND_FALSIFIED_AUDIT_PARSE)
        except VerificationError as exc:
            require(exc.code is Code.COMPOUND_FALSIFIED_AUDIT_PARSE,
                    f"wrong audit code {exc.code.value}", Code.FAULT_SUITE_FAILURE)
        else:
            raise VerificationError("negative audit wording survived", Code.FAULT_SUITE_FAILURE)
    raise VerificationError("negative audit cases rejected", Code.COMPOUND_FALSIFIED_AUDIT_PARSE)


def check_pin_copy(root: Path, names: dict[str, str], verify: Callable, target: str, tamper: bool) -> None:
    with TemporaryDirectory(prefix=".f0c-pin-test-", dir=HERE) as staged:
        copy = Path(staged)
        for name in names:
            path = copy / name
            path.parent.mkdir(parents=True, exist_ok=True)
            raw = (root / name).read_bytes()
            if tamper and name == target:
                raw = bytes((raw[0] ^ 1,)) + raw[1:]
            path.write_bytes(raw)
        require(len(verify(copy)) == len(names), "copy did not check every digest", Code.FAULT_SUITE_FAILURE)


class BadRay(exact.BareIntegralStructure):
    def lat(self, space: bool, n: int) -> exact.Lattice:
        if space and n == 6:
            return self.place.ball(3)
        return super().lat(space, n)


class BadModularity(exact.BarePlaceModule):
    def mapSup(self, source: exact.Lattice, matrix: int, target: exact.Lattice) -> exact.Lattice:
        return self.twist(super().mapSup(source, matrix, target), 1)


class BadMemMapSup(exact.BarePlaceModule):
    """Preserves val, modularity, and mem_infComap while breaking mem_mapSup."""

    def mapSup(self, source: exact.Lattice, matrix: int, target: exact.Lattice) -> exact.Lattice:
        good = super().mapSup(source, matrix, target)
        if source == self.basePow and matrix == exact.T_GEN and target == self.ball(3):
            return (good[0] + 4, good[1] - 4)
        return good


class BadMemInfComap(exact.BarePlaceModule):
    """Preserves val, modularity, and mem_mapSup while breaking mem_infComap."""

    def infComap(self, source: exact.Lattice, matrix: int, target: exact.Lattice) -> exact.Lattice:
        good = super().infComap(source, matrix, target)
        if source == self.basePow and matrix == exact.T_GEN and target == self.ball(3):
            return (good[0] - 4, good[1] + 4)
        return good


class BadTwist(exact.BarePlaceModule):
    @staticmethod
    def twist(lattice: exact.Lattice, shift: int) -> exact.Lattice:
        return exact.BarePlaceModule.twist(lattice, shift + 1)


class BadIndex(exact.BareIntegralStructure):
    def truncatedIndex(self, matrix: int, space: bool, n: int) -> Q:
        result = super().truncatedIndex(matrix, space, n)
        if matrix == exact.T_GEN and space and n == 3:
            return result + Q(1, 17)
        return result


def grade_mutant(harness, verdict: dict, gate: str, field: str, value: object, *, zero: bool = True) -> None:
    changed = deepcopy(verdict)
    changed["gates"][gate][field] = value
    raw_grade = harness.grade_verdict(changed)
    if zero:
        require(not raw_grade["gates"][gate]["passed"] and raw_grade["final_score"] == "0.000000000000",
                f"vendored harness did not zero {gate}", Code.FAULT_SUITE_FAILURE)
    grader.grade_authored_verdict(harness, changed)


def check_frame_swap() -> None:
    observed = dict(grader.EXPECTED_FRAMES)
    observed["ray"] -= 1
    observed["axiom"] += 1
    require(sum(observed.values()) == sum(grader.EXPECTED_FRAMES.values()),
            "frame-swap fixture changed total", Code.FAULT_SUITE_FAILURE)
    grader.verify_frame_counts(observed)


def check_integer_tail_mutant() -> None:
    fact_sum = exact.fact_sum
    with patch.object(exact, "fact_sum", lambda n: fact_sum(n) + (100 if n == 3 else 0)):
        exact.check_tail_bound(2, 1, Q(7, 4))


def check_fourier_spacing_mutant() -> None:
    orig = exact.factorial_index
    with patch.object(exact, "factorial_index", lambda m: Q(5, 3) if m == 2 else orig(m)):
        exact.refute_rational_lub(exact.FACTORIAL, Q(3, 1))


def check_float_tricks_rejected() -> None:
    for bad_src in ("value = 1 / 2\n", "value = DEPTH / 60\n", "value = 2 ** -1\n", "_f = float\n"):
        try:
            check_python_source(bad_src)
        except VerificationError as exc:
            require(exc.code is Code.FLOAT_FORBIDDEN,
                    f"wrong float code {exc.code.value}", Code.FAULT_SUITE_FAILURE)
        else:
            raise VerificationError(f"float trick survived: {bad_src!r}", Code.FAULT_SUITE_FAILURE)
    raise VerificationError("all float tricks rejected", Code.FLOAT_FORBIDDEN)


@dataclass(frozen=True)
class Fault:
    issue: int
    name: str
    code: Code
    planted: Callable[[], object]
    twin: Callable[[], object]


def fault_cases(harness, verdict: dict, baseline: dict) -> tuple[Fault, ...]:
    model = exact.realize_prefix((1, 0))
    place = model.place
    equal_pair = exact.realize_prefix((Q(1, 2), Q(1, 2), 0))
    bad_mem_sup = exact.BareIntegralStructure(BadMemMapSup(equal_pair.place.atoms))
    bad_mem_inf = exact.BareIntegralStructure(BadMemInfComap(equal_pair.place.atoms))
    indices = tuple(model.truncatedIndex(exact.T_GEN, True, n) for n in range(4))
    geometric = exact.RationalLubWitness(exact.GEOMETRIC, Q(1))
    finite = exact.RationalLubWitness(exact.SMITH_ROTATED, Q(1))
    budget = exact.HeightBudgetWitness(exact.FACTORIAL, Q(2))
    grade_clean = lambda: grader.grade_authored_verdict(harness, verdict)
    raw_verdict = harness.canonical_json(verdict).encode("ascii")
    perturb_scores = dict(verdict["gates"]["equivariance"]["perturbed_scores"])
    del perturb_scores["finite_place_order_reversal"]

    def claim(kind: exact.Claim, witness: object) -> object:
        return exact.verify_claim(kind, witness, exact.Frames())

    def core_copy(tamper: bool) -> None:
        check_pin_copy(exact.CORE, exact.CORE_PINS, exact.verify_upstream, "Definition/PlaceLattices.lean", tamper)

    def helper_copy(tamper: bool) -> None:
        check_pin_copy(grader.HELPERS, grader.HELPER_PINS, grader.verify_helpers, "gates.py", tamper)

    def modularity(module: exact.BarePlaceModule) -> None:
        exact.check_modularity(module, place.basePow, 2, place.ball(1))

    def twist(module: exact.BarePlaceModule) -> None:
        exact.check_val_twist(module, place.ball(1), 2)

    def ray(structure: exact.BareIntegralStructure) -> None:
        exact.check_ray(place, lambda n: structure.lat(True, n), 1, 2, 3)

    def index(structure: exact.BareIntegralStructure) -> None:
        exact.verify_profile(exact.SMITH_SCALAR, exact.Frames(), "index_fixture", structure)

    def saturation(values: tuple[Q, ...]) -> None:
        exact.check_saturation(model, exact.T_GEN, True, values, 1, 3)

    return (
        Fault(171, "non_concave_profile", Code.NON_CONCAVE_PROFILE,
              lambda: exact.realize_prefix((Q(1, 3), Q(1, 2))), lambda: exact.realize_prefix((Q(1, 2), Q(1, 3)))),
        Fault(171, "negative_step", Code.NEGATIVE_STEP,
              lambda: exact.realize_prefix((1, -Q(1, 3))), lambda: exact.realize_prefix((1, 0))),
        Fault(171, "ceiling_exceeded", Code.CEILING_EXCEEDED,
              lambda: exact.realize_prefix((Q(5, 4), 0)), lambda: exact.realize_prefix((1, 0))),
        Fault(171, "broken_isray", Code.BROKEN_ISRAY,
              lambda: ray(BadRay(place)), lambda: ray(model)),
        Fault(171, "modularity_violation", Code.MODULARITY_VIOLATION,
              lambda: modularity(BadModularity(place.atoms)), lambda: modularity(place)),
        Fault(171, "core_axiom_mem_mapsup", Code.CORE_AXIOM_VIOLATION,
              lambda: exact.verify_axioms(bad_mem_sup, exact.Frames(), "bad_mem_sup"),
              lambda: exact.verify_axioms(equal_pair, exact.Frames(), "good_mem")),
        Fault(171, "core_axiom_mem_infcomap", Code.CORE_AXIOM_VIOLATION,
              lambda: exact.verify_axioms(bad_mem_inf, exact.Frames(), "bad_mem_inf"),
              lambda: exact.verify_axioms(equal_pair, exact.Frames(), "good_mem")),
        Fault(171, "val_twist_drift", Code.VAL_TWIST_DRIFT,
              lambda: twist(BadTwist(place.atoms)), lambda: twist(place)),
        Fault(171, "index_mismatch", Code.INDEX_MISMATCH,
              lambda: index(BadIndex(place)), lambda: index(model)),
        Fault(171, "corrupt_shipped_verdict", Code.INDEX_MISMATCH,
              lambda: grader.verify_shipped_verdict(harness, raw_verdict, raw_verdict + b" "),
              lambda: grader.verify_shipped_verdict(harness, raw_verdict, raw_verdict)),
        Fault(171, "broken_saturation", Code.BROKEN_SATURATION,
              lambda: saturation((*indices[:-1], indices[-1] + Q(1, 17))), lambda: saturation(indices)),
        Fault(171, "invalid_height_budget", Code.INVALID_HEIGHT_BUDGET,
              lambda: claim(exact.Claim.UNIFORM_HEIGHT_BUDGET, replace(budget, budget=Q(3, 2))),
              lambda: claim(exact.Claim.UNIFORM_HEIGHT_BUDGET, budget)),
        Fault(171, "fourier_bound_breach", Code.FOURIER_BOUND_BREACH,
              lambda: exact.check_tail_bound(2, 3, Q(13, 8)), lambda: exact.check_tail_bound(2, 3, Q(7, 4))),
        Fault(171, "fourier_integer_tail_breach", Code.FOURIER_BOUND_BREACH,
              check_integer_tail_mutant, lambda: exact.check_tail_bound(2, 1, Q(7, 4))),
        Fault(171, "fourier_spacing_breach", Code.FOURIER_BOUND_BREACH,
              check_fourier_spacing_mutant, lambda: exact.refute_rational_lub(exact.FACTORIAL, Q(2, 1))),
        Fault(172, "upstream_core_tampered", Code.UPSTREAM_CORE_TAMPERED,
              lambda: core_copy(True), lambda: core_copy(False)),
        Fault(172, "helper_digest_drift", Code.HELPER_DIGEST_DRIFT,
              lambda: helper_copy(True), lambda: helper_copy(False)),
        Fault(171, "decoy_survived", Code.DECOY_SURVIVED,
              lambda: grade_mutant(harness, verdict, "decoy_collapse", "decoy_score", "1"), grade_clean),
        Fault(171, "decoy_above_exact_chance", Code.DECOY_SURVIVED,
              lambda: grade_mutant(harness, verdict, "decoy_collapse", "decoy_score", "1/20", zero=False), grade_clean),
        Fault(171, "missing_equivariance_perturb", Code.MISSING_EQUIVARIANCE_PERTURB,
              lambda: grade_mutant(harness, verdict, "equivariance", "perturbed_scores", perturb_scores), grade_clean),
        Fault(171, "equivariance_no_op", Code.MISSING_EQUIVARIANCE_PERTURB,
              lambda: grader.check_changed(place.atoms, place.atoms, "same"),
              lambda: grader.check_changed(place.atoms, tuple(reversed(place.atoms)), "reverse")),
        Fault(171, "equivariance_broken_baseline", Code.BAD_EQUIVARIANCE,
              lambda: check_equivariance_sensitivity(baseline, mode="profiles"),
              lambda: check_equivariance_sensitivity(baseline, mode="clean")),
        Fault(171, "equivariance_place_order_broken", Code.BAD_EQUIVARIANCE,
              lambda: check_equivariance_sensitivity(baseline, mode="smith"),
              lambda: check_equivariance_sensitivity(baseline, mode="clean")),
        Fault(171, "vacuous_max_drop", Code.VACUOUS_MAX_DROP,
              lambda: grade_mutant(harness, verdict, "equivariance", "max_drop", 1), grade_clean),
        Fault(171, "bad_positive_control", Code.BAD_POSITIVE_CONTROL,
              lambda: grade_mutant(harness, verdict, "positive_control", "control_score", 0), grade_clean),
        Fault(171, "dropped_frame", Code.DROPPED_FRAME,
              lambda: grade_mutant(harness, verdict, "frame_parity", "actual_count",
                                   verdict["gates"]["frame_parity"]["actual_count"] - 1), grade_clean),
        Fault(171, "wrong_frame_kind_same_total", Code.DROPPED_FRAME,
              check_frame_swap, lambda: grader.verify_frame_counts(grader.EXPECTED_FRAMES)),
        Fault(173, "binary_float_input", Code.FLOAT_FORBIDDEN,
              lambda: exact.realize_prefix((ast.literal_eval("0.5"),)),
              lambda: exact.realize_prefix((Q(1, 2),))),
        Fault(173, "binary_float_grader", Code.FLOAT_FORBIDDEN,
              lambda: grader.grade_authored_verdict(harness, dict(verdict, eps=ast.literal_eval("0.05"))),
              grade_clean),
        Fault(173, "binary_float_literal", Code.FLOAT_FORBIDDEN,
              lambda: check_python_source("value = 0.5\n"), lambda: check_python_source("value = Q(1, 2)\n")),
        Fault(173, "binary_float_int_div", Code.FLOAT_FORBIDDEN,
              check_float_tricks_rejected, lambda: check_python_source("value = Q(1, 2)\n")),
        Fault(173, "bare_assert_detected", Code.BARE_ASSERT_DETECTED,
              lambda: check_python_source("assert False\n"), lambda: check_python_source('"assert False"\n')),
        Fault(174, "compound_falsified_audit_parse", Code.COMPOUND_FALSIFIED_AUDIT_PARSE,
              check_compound_audit, lambda: check_audit_case(CLEAN_AUDIT, None)),
        Fault(174, "missing_id_adverse_audit", Code.COMPOUND_FALSIFIED_AUDIT_PARSE,
              check_escaped_adverse, lambda: check_audit_case(CLEAN_AUDIT, None)),
        Fault(174, "negative_prose_audit", Code.COMPOUND_FALSIFIED_AUDIT_PARSE,
              check_negative_prose_audit, lambda: check_audit_case(CLEAN_AUDIT, None)),
        Fault(174, "cs33_no_input", Code.CS33_NO_INPUT,
              lambda: check_audit_case("", Code.CS33_NO_INPUT), lambda: check_audit_case(CLEAN_AUDIT, None)),
        Fault(174, "cs33_header_only", Code.CS33_NO_INPUT,
              lambda: check_audit_case(AUDIT_HEADER, Code.CS33_NO_INPUT),
              lambda: check_audit_case(CLEAN_AUDIT, None)),
        Fault(175, "geometric_witness_swap", Code.CLAIM_WITNESS_MISMATCH,
              lambda: claim(exact.Claim.IRRATIONAL_SUPREMUM, geometric),
              lambda: claim(exact.Claim.RATIONAL_LUB_EXISTS, geometric)),
        Fault(175, "finite_smith_witness_swap", Code.CLAIM_WITNESS_MISMATCH,
              lambda: claim(exact.Claim.IRRATIONAL_SUPREMUM, finite),
              lambda: claim(exact.Claim.RATIONAL_LUB_EXISTS, finite)),
        Fault(175, "height_budget_witness_swap", Code.CLAIM_WITNESS_MISMATCH,
              lambda: claim(exact.Claim.RATIONAL_LUB_EXISTS, budget),
              lambda: claim(exact.Claim.UNIFORM_HEIGHT_BUDGET, budget)),
        Fault(171, "equivariance_drop", Code.BAD_EQUIVARIANCE,
              lambda: grade_mutant(harness, verdict, "equivariance", "perturbed_scores",
                                   dict(verdict["gates"]["equivariance"]["perturbed_scores"],
                                        positive_weight_rescaling="0")), grade_clean),
        Fault(171, "harness_hard_zero_enforced", Code.HARNESS_HARD_ZERO_BROKEN,
              lambda: check_hard_zero(_BrokenHardZeroHarness(harness), verdict),
              lambda: check_hard_zero(harness, verdict)),
        Fault(173, "binary_float_call", Code.FLOAT_FORBIDDEN,
              lambda: check_python_source('x = float("0.5")\n'),
              lambda: check_python_source('x = Q(1, 2)\n')),
        Fault(171, "readme_corruption", Code.README_INTEGRITY_FAILED,
              lambda: check_readme_bytes((HERE.parent / "README.md").read_bytes().replace(b"45,555", b"45,556", 1)),
              lambda: check_readme_bytes((HERE.parent / "README.md").read_bytes())),
        Fault(171, "python_readme_corruption", Code.README_INTEGRITY_FAILED,
              lambda: check_python_readme_bytes((HERE / "README.md").read_bytes().replace(b"45 faults", b"46 faults", 1)),
              lambda: check_python_readme_bytes((HERE / "README.md").read_bytes())),
    )


def run_faults(harness, verdict: dict, baseline: dict) -> dict:
    cases = fault_cases(harness, verdict, baseline)
    require(len(cases) >= 20 and len({case.name for case in cases}) == len(cases),
            "fault registry has too few distinct cases", Code.FAULT_SUITE_FAILURE)
    killed, clean, issues = {}, [], Counter()
    for case in cases:
        try:
            case.planted()
        except VerificationError as error:
            require(error.code is case.code, f"{case.name}: expected {case.code.value}, got {error.code.value}",
                    Code.FAULT_SUITE_FAILURE)
        else:
            raise VerificationError(f"fault survived: {case.name}", Code.FAULT_SUITE_FAILURE)
        killed[case.name] = case.code.value
        try:
            case.twin()
        except VerificationError as error:
            raise VerificationError(f"clean twin failed: {case.name}: {error}", Code.FAULT_SUITE_FAILURE) from None
        clean.append(case.name)
        issues[case.issue] += 1
    require(set(issues) == set(ISSUES), "missing aletheia coverage", Code.FAULT_SUITE_FAILURE)
    return {"status": "PASS", "planted_faults": len(killed), "clean_twins": len(clean),
            "distinct_error_codes": len(set(killed.values())), "issues": dict(sorted(issues.items())),
            "killed": killed, "accepted_twins": clean}


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--audit", action="store_true", help="read Markdown audit rows from stdin")
    args = parser.parse_args()
    try:
        if args.audit:
            print(f"PASS {len(accept_audit(sys.stdin.read()))} audit rows")
        else:
            harness = grader.load_harness()
            verdict, report = grader.run(harness)
            baseline = exact.verify_baseline(exact.Frames())
            syntax = check_sources()
            check_lean_inventory()
            check_readme_bytes((HERE.parent / "README.md").read_bytes())
            check_python_readme_bytes((HERE / "README.md").read_bytes())
            faults = run_faults(harness, verdict, baseline)
            print(harness.canonical_json({"spectrum": report, "source_hygiene": syntax, "faults": faults}), end="")
    except VerificationError as error:
        print(error, file=sys.stderr)
        return 2 if error.code is Code.CS33_NO_INPUT else 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
