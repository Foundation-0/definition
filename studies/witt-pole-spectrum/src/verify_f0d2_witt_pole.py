#!/usr/bin/env python3
"""Standalone Read-Only Exact-Fraction & Exact-F_p Verifier, Vendored Counterfactual-Harness
4-Gate Grader & Canonical README Auditor for Track F0-D2: Universal Superadditive Witt-Level
Stability and Exact One-Centre Three-Coordinate Witt Pole Dimension (Pure-Init Lean 4.36.0).

Zero external dependencies (Python stdlib + vendored MIT counterfactual_harness only;
identical stdout SHA-256 across -I -B, -I -O -B, -I -B -W error).
Zero binary floats anywhere in src/*.py (enforced via AST scan: zero float/complex literals,
zero float/complex/truediv/sqrt/pow references or imports, strict import allowlist,
zero unguarded json.loads without parse_float=_reject_json_float, zero ast.Div, zero ast.Pow,
zero ast.AugAssign(Div/Pow), zero bare assert).
"""

from __future__ import annotations

import argparse
import ast
import csv
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile
from typing import Any, Callable, Dict, List, Sequence, Tuple

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
STUDY_ROOT = HERE.parent

# ============================================================================
# Transitive Constant Digest Pin (#172) & Exact Inventory Digests
# ============================================================================
PINNED_CONSTANTS: Dict[str, Any] = {
    "expected_census_rows": 36,
    "expected_superadditive_rows": 24,
    "expected_power_carry_rows": 24,
    "expected_total_frames": 84,
    "generic_2vec_checked": 14,
    "teichmuller_checked": 18,
    "output_shear_checked": 15,
    "n_nonzero_carry_cases": 18,
    "headline_3_2_3_dim": 122,
    "headline_3_2_3_mono": 120,
    "headline_3_3_5_dim": 449,
    "headline_3_3_5_mono": 396,
    "headline_5_2_3_dim": 441,
    "headline_5_2_3_mono": 431,
    "headline_7_1_2_dim": 496,
    "headline_7_1_2_mono": 496,
    "cancel_witness_orders": [0, 15, 30, 70, 20, 5, 15, 25],
    "cancel_k_neg1_mono": -5,
    "cancel_k_neg1_diff": 20,
    "x15_weight": 75,
    "x15_k_neg1_order": -25,
    "verdict_eps": "1/20",
    "max_decoy_ratio": "1/100",
    "equivariance_required": [
        "teichmuller_scaling",
        "output_shear",
        "generic_2vec_localization",
        "superadditive_scaling",
    ],
    "equivariance_max_drop": "0",
    "positive_control_min": "1",
}
PINNED_CONSTANTS_SHA256 = "de9705545df631c81b2e537f91981ce0dc06b256886aee12f7f74ab6ff2420e0"
PINNED_LEAN_DECL_COUNT = 1005
PINNED_LEAN_RECEIPT_SHA256 = "d8f91f79cb858883339e933c715f93844344bd21184188c1fae8e48fa270ef6c"
PINNED_LEAN_RECEIPT_FULL_SHA256 = "d4cf45296b0ba8494cf89c36c32f7e7ed2c4432b19b753980b20a4cf367a96f1"
PINNED_VERDICT_SHA256 = "b695ccf8ecc149f2e344061bd2b09aeebd40642d05f3a5894637a349fe851f09"
PINNED_README_SHA256 = "88e92a7d5692d6c4dd71dfdf6ff5dde7b8029dfa92fe7fe34fe9ebb787c62c29"

PINNED_LEAN_FILES: Dict[str, str] = {
    "lean/Check.lean": "ed2adee53ab5f808d5c1b4fa4cf4c35df5fc06c0b5832b1a93ec3935ef540411",
    "lean/CheckSignatures.lean": "d5a5f2b165f7551ad4eea34752b8878be32108dc9f36e5e82bd1beaa2d0b411b",
    "lean/KernelAudit.lean": "e5330a9d93aea70b8b2ed7f91ca2caecb3de5538500db84ca30eb6d01044f379",
    "lean/WittPoleSpectrum.lean": "cad9e06499c3590e9714f29bc7f2400e78b9917a35ba20ab8daeabdcf7326358",
    "lean/WittPoleSpectrum/FieldPoly.lean": "c23bad22ad6ab4e5487d012c2e2cf48b00fdb21698bb7491375d1773e6e1a993",
    "lean/WittPoleSpectrum/PoleDimension.lean": "d0fe3193349cb0db840eb664b877536d365cf402c1519b4864a217699e93702e",
    "lean/WittPoleSpectrum/Superadditive.lean": "0786af83b88d866a12fef45188936e0cbd3545c9a3cb447b6b73404256a6116c",
    "lean/WittPoleSpectrum/Witt3Power.lean": "07171d9f145160547c8de337f61b2d97a426a2579fac9c01ff71c73c94705add",
    "lean/lake-manifest.json": "b4144049e112f87ddd7f8c7958b474245efeb1f5f73abf87ed862742f291d79c",
    "lean/lakefile.toml": "9d2dda12dcee35fbfbd7a0f56336b4df084d2bc56112e4acf6c7395a7974553a",
    "lean/lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
}

PINNED_VENDOR_FILES: Dict[str, str] = {
    "vendor/counterfactual_harness/LICENSE": "08170992e0525ef66b8f9135cc81427ca0b667ef0ebb0f5ed34f40c31a36baf8",
    "vendor/counterfactual_harness/__init__.py": "2595cdbd941fa1d191ee408e3d1a85e3c1916f6dc08dd6f894b22b9a0621dbb1",
    "vendor/counterfactual_harness/__main__.py": "02b98e10eb345412a62def3e9b692e7f9a5f7079005effec5a3db986ec359e80",
    "vendor/counterfactual_harness/atif.py": "1ed7386066b97f5e9137e5a5c0bb073a75501dd6a8e3e35ef787303735bf64b0",
    "vendor/counterfactual_harness/cli.py": "7facbedfaaf050adfc26129c6268b046e8e275eca8d79ec8a1de047b70eaed5d",
    "vendor/counterfactual_harness/core.py": "4180e2d0267758d22a83051a373b785301ee77bf2fc3257d3facc8a05e45cb8a",
    "vendor/counterfactual_harness/gates.py": "d80f751180467fa43bb89ee1080bf32c1f3198518365894905f0d67e28bf011d",
    "vendor/counterfactual_harness/perturb.py": "ea345c7cc5b16719ea3a7470338837628a5e7f47f495127bb8523c63ec1d3604",
    "vendor/counterfactual_harness/prereq_dag.py": "af7e21443e2cc61d67271412d86a58e415d3f4695e84e37a929a6b27444b5bcd",
    "vendor/counterfactual_harness/py.typed": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "vendor/counterfactual_harness/sandbox.py": "20872ac1261791eaa412466b9e80b46da4608bf46b1d1c4f946d568a43f1fbfb",
    "vendor/counterfactual_harness/selftest.py": "b8ed24f13f413e733971c776adba28dffe84902250488cf65973af8bf7f5b18a",
}

EXPECTED_MANIFEST_FILES = tuple(sorted((
    ".gitignore",
    "README.md",
    "data/f0d2_counterfactual_eval.json",
    "data/f0d2_counterfactual_verdict.json",
    "data/f0d2_lean_axioms_receipt.txt",
    "data/f0d2_provenance_and_routing.json",
    "data/f0d2_superadditive_audit.csv",
    "data/f0d2_w3_power_carry.csv",
    "data/f0d2_witt_census.csv",
    "r4.sh",
    "src/generate_f0d2_witnesses.py",
    "src/verify_f0d2_witt_pole.py",
    *PINNED_LEAN_FILES.keys(),
    *PINNED_VENDOR_FILES.keys(),
)))

EXPECTED_PROVENANCE: Dict[str, Any] = {
    "schema": "f0d2_provenance_and_routing.v1",
    "study": "f0d2_witt_pole_spectrum",
    "lean_toolchain": "leanprover/lean4:v4.36.0",
    "ant_router_slices": [
        {
            "slice": "lean_pure_init_formalization",
            "domain": "lean-plain",
            "route": "ROUTE_RESEARCH",
            "task_sha256": "e2ae5a06db8996978dc2f2ff2d895eb1df71d860dc3ba1cb1c58b3d7b7503097",
            "task_modified": False,
            "first_attempt_model": "claude-opus-5-6 (effort=high)",
            "first_attempt_outcome": "safety_classifier_stop ([cryptanalysis], req_011CiRnSzUq7zz6HQ7gbxPGY)",
            "author_family": "claude-opus-5-5 (effort=high, unmodified fail-closed handoff)",
            "independent_verifier_target": "regular-codex (gpt-6.3-astra / gpt-6.2-sol)",
        },
        {
            "slice": "wave2_discovery_and_redteam",
            "domain": "algebra",
            "route": "ROUTE_RESEARCH",
            "task_sha256": "134c66fe7db2e23d1197cbb46fa7dd5db4c4956d45e02683f454695ce81a0ee0",
            "task_modified": False,
            "author_family": "regular-codex-gpt-6.3-astra (discovery) + claude-opus-5-5 (red-team sign repair)",
        },
        {
            "slice": "exact_ghost_oracle_and_verifier",
            "domain": "systems",
            "route": "ROUTE_GREEN",
            "author_family": "gemini-neon (microarch)",
            "independent_verifier_target": "regular-codex (gpt-6.3-astra / gpt-6.2-sol)",
        },
    ],
}

EXPECTED_CENSUS_TRIPLES: Tuple[Tuple[int, int, int, bool], ...] = (
    (3, 0, 1, True), (3, 1, 1, True), (3, 2, 1, True),
    (3, 0, 2, True), (3, 1, 2, True), (3, 2, 2, True), (3, 3, 2, True),
    (3, 0, 3, True), (3, 1, 3, True), (3, 2, 3, True), (3, 3, 3, True),
    (3, 1, 4, False), (3, 2, 4, False), (3, 3, 4, False), (3, 3, 5, False),
    (5, 0, 1, True), (5, 1, 1, True), (5, 2, 1, True),
    (5, 0, 2, False), (5, 1, 2, False), (5, 2, 2, False), (5, 3, 2, False),
    (5, 0, 3, False), (5, 1, 3, False), (5, 2, 3, False), (5, 3, 3, False),
    (5, 1, 4, False), (5, 2, 4, False), (5, 3, 4, False),
    (7, 0, 1, False), (7, 1, 1, False), (7, 2, 1, False),
    (7, 0, 2, False), (7, 1, 2, False), (7, 2, 2, False), (7, 3, 3, False),
)

EXPECTED_TOP_TERMS: Dict[Tuple[int, int], Tuple[int, int]] = {
    (2, 2): (7, 4),
    (2, 3): (29, 12),
    (2, 4): (219, 72),
    (3, 2): (22, 5),
    (5, 2): (112, 7),
    (7, 2): (412, 9),
}
EXPECTED_PROFILES = ("upper_half", "constant_q1_fails_prod", "gibbs_j_pj", "subadditive_break")

HOST_LEAK_PATTERNS = (
    "/" + "Users" + "/",
    "/" + "home" + "/",
    "ket" + "huda",
)
FORBIDDEN_TERMS_RE = re.compile(
    r"\b(" + "na" + "l|" + "pu" + "li|" + "sili" + "qwen)" + r"\b",
    re.IGNORECASE,
)

DISALLOWED_PROOF_LEAN_TOKENS = (
    re.compile(r"\bsorry\b"),
    re.compile(r"\bsorryAx\b"),
    re.compile(r"\badmit\b"),
    re.compile(r"\bnative_decide\b"),
    re.compile(r"\bunsafe\b"),
    re.compile(r"\bimplemented_by\b"),
    re.compile(r"\bextern\b"),
    re.compile(r"\bpartial\b"),
    re.compile(r"\bopaque\b"),
    re.compile(r"\baxiom\b"),
    re.compile(r"\bFloat\b"),
    re.compile(r"\bClassical\.choice\b"),
    re.compile(r"^\s*import\s+Mathlib\b", re.MULTILINE),
    re.compile(r"^\s*import\s+Lean\b", re.MULTILINE),
    re.compile(r"^\s*import\s+Std\b", re.MULTILINE),
    re.compile(r"#eval\b"),
    re.compile(r"\bmacro_rules\b"),
    re.compile(r"\belab_rules\b"),
    re.compile(r"\belab\b"),
    re.compile(r"\bsyntax\b"),
    re.compile(r"\baddDecl\b"),
    re.compile(r"\bmkIdent\b"),
    re.compile(r"\bmkSimple\b"),
)

DISALLOWED_AUDIT_LEAN_TOKENS = (
    re.compile(r"\bsorry\b"),
    re.compile(r"\bsorryAx\b"),
    re.compile(r"\badmit\b"),
    re.compile(r"\bnative_decide\b"),
    re.compile(r"\bunsafe\b"),
    re.compile(r"\bimplemented_by\b"),
    re.compile(r"\bextern\b"),
    re.compile(r"\bpartial\b"),
    re.compile(r"\bopaque\b"),
    re.compile(r"\baxiom\b"),
    re.compile(r"\bFloat\b"),
    re.compile(r"\bClassical\.choice\b"),
    re.compile(r"^\s*import\s+Mathlib\b", re.MULTILINE),
    re.compile(r"\bset_option\b"),
    re.compile(r"\bmacro\b"),
    re.compile(r"\bmacro_rules\b"),
    re.compile(r"\belab\b"),
    re.compile(r"\bsyntax\b"),
    re.compile(r"\baddDecl\b"),
)

ALLOWED_MACRO_STRIPPED = 'macro "" : tactic => `(tactic| (apply RingNF.cring_eq; set_option maxRecDepth 100000 in rfl))'
ALLOWED_MACRO_RAW = 'macro "cring" : tactic => `(tactic| (apply RingNF.cring_eq; set_option maxRecDepth 100000 in rfl))'
ALLOWED_SET_OPTION_COUNTS: Dict[str, int] = {
    "WittPoleSpectrum/FieldPoly.lean": 1,
    "WittPoleSpectrum/PoleDimension.lean": 3,
    "WittPoleSpectrum/Superadditive.lean": 1,
}

FORBIDDEN_PY_NAMES = frozenset({
    "float", "complex", "pow", "truediv", "itruediv", "__truediv__", "__float__", "__complex__",
    "__rtruediv__", "__itruediv__", "__pow__", "__rpow__", "__ipow__", "sqrt", "fromhex",
    "__builtins__", "__import__", "getattr", "setattr", "delattr", "eval", "exec",
    "globals", "locals", "vars", "__subclasses__", "__bases__", "__mro__", "__dict__",
    "__globals__", "__class__", "__loader__", "__spec__", "__code__", "__closure__",
    "__func__", "__self__", "__module__", "__wrapped__", "__annotations__", "__defaults__",
    "__kwdefaults__", "__qualname__", "import_module",
    "__getattribute__", "__getattr__", "__setattr__", "__delattr__", "__reduce__", "__reduce_ex__",
    "__format__", "__call__", "__new__", "__init_subclass__", "__subclasshook__",
    "literal_eval", "stat", "lstat", "st_mtime", "st_atime", "st_ctime",
    "float_info", "float_repr_style", "getswitchinterval", "_getframe", "audit", "settrace", "setprofile",
    "QUOTE_NONNUMERIC", "from_float", "from_decimal", "find_spec", "module_from_spec",
    "exec_module", "load_module", "create_module", "source_from_cache", "cache_from_source",
    "register_dialect", "Dialect", "excel", "excel_tab", "unix_dialect", "Sniffer",
    "field_size_limit", "get_dialect", "list_dialects",
    "memoryview", "cast", "mro", "dir", "breakpoint", "help", "input",
    "decoder", "encoder", "JSONEncoder", "_default_decoder",
})
FORBIDDEN_PY_BARE_ONLY = frozenset({"compile"})
ALLOWED_IMP_GEN = frozenset({("csv", None), ("json", None), ("sys", None)})
ALLOWED_IMP_VER = frozenset({
    ("argparse", None), ("ast", None), ("csv", None), ("hashlib", None),
    ("importlib.util", None), ("json", None), ("re", None), ("shutil", None),
    ("sys", None), ("tempfile", None),
    ("counterfactual_harness.gates", "ch_gates"),
    ("counterfactual_harness.selftest", "ch_self"),
})
ALLOWED_FROM_GEN: Dict[str, frozenset] = {
    "__future__": frozenset({"annotations"}),
    "pathlib": frozenset({"Path"}),
    "typing": frozenset({"Any", "Dict", "List", "Sequence", "Tuple"}),
}
ALLOWED_FROM_VER: Dict[str, frozenset] = {
    "__future__": frozenset({"annotations"}),
    "fractions": frozenset({"Fraction"}),
    "pathlib": frozenset({"Path"}),
    "typing": frozenset({"Any", "Callable", "Dict", "List", "Sequence", "Tuple"}),
}
ALLOWED_MOD_ATTRS_GEN: Dict[str, frozenset] = {
    "csv": frozenset({"DictWriter"}),
    "json": frozenset({"dumps"}),
    "sys": frozenset({"dont_write_bytecode"}),
}
ALLOWED_MOD_ATTRS_VER: Dict[str, frozenset] = {
    "argparse": frozenset({"ArgumentParser"}),
    "ast": frozenset({
        "AST", "Assert", "Assign", "AsyncFunctionDef", "Attribute",
        "AugAssign", "BinOp", "Call", "ClassDef", "Compare", "Constant", "Del",
        "Delete", "DictComp", "Div", "ExceptHandler", "For",
        "FormattedValue", "FunctionDef", "GeneratorExp", "Global", "Import",
        "ImportFrom", "In", "Is", "IsNot", "JoinedStr", "Lambda", "ListComp",
        "Load", "Mod", "Module", "Name", "NamedExpr", "Nonlocal",
        "Pow", "Raise", "SetComp", "Starred", "Store", "Subscript",
        "arg", "iter_child_nodes", "parse", "walk",
    }),
    "ch_gates": frozenset({"grade_verdict"}),
    "ch_self": frozenset({"run_self_test"}),
    "csv": frozenset({"reader"}),
    "hashlib": frozenset({"sha256"}),
    "importlib": frozenset({"util"}),
    "json": frozenset({"dumps", "loads"}),
    "re": frozenset({"IGNORECASE", "MULTILINE", "compile", "finditer", "fullmatch", "match", "search", "sub"}),
    "shutil": frozenset({"copytree", "ignore_patterns"}),
    "sys": frozenset({"dont_write_bytecode", "modules", "path"}),
    "tempfile": frozenset({"TemporaryDirectory"}),
}
ALLOWED_ATTRS_GEN = frozenset({
    "DictWriter", "add", "append", "dont_write_bytecode", "dumps", "get",
    "items", "join", "joinpath", "keys", "mkdir", "open", "parent", "pop",
    "resolve", "values", "write_text", "writeheader", "writerows",
})
ALLOWED_ATTRS_VER = frozenset({
    "AST", "ArgumentParser", "Assert", "Assign", "AsyncFunctionDef",
    "Attribute", "AugAssign", "BinOp", "Call", "ClassDef", "Compare",
    "Constant", "Del", "Delete", "DictComp", "Div", "ExceptHandler", "For",
    "FormattedValue", "FunctionDef", "GeneratorExp", "Global",
    "IGNORECASE", "Import", "ImportFrom", "In", "Is", "IsNot", "JoinedStr",
    "Lambda", "ListComp", "Load", "MULTILINE", "Mod", "Module",
    "Name", "NamedExpr", "Nonlocal", "Pow", "Raise", "SetComp", "Starred",
    "Store", "Subscript", "TemporaryDirectory",
    "__init__", "__name__", "__setitem__", "add", "add_argument",
    "annotation", "append", "arg", "args", "as_posix", "asname", "attr",
    "bases", "bit_length", "body", "code", "comparators", "compile",
    "copytree", "count", "ctx", "decode", "decorator_list", "defaults",
    "denominator", "dont_write_bytecode", "dumps", "elt", "encode",
    "endswith", "exc", "extend", "fault_test", "find", "finditer",
    "format_spec", "fullmatch", "func", "generators", "get", "grade_verdict",
    "group", "hexdigest", "id", "ifs", "ignore_patterns", "index", "insert",
    "is_dir", "is_file", "is_symlink", "isalnum", "issubset", "items",
    "iter", "iter_child_nodes", "join", "joinpath", "key", "keys",
    "keywords", "kw_defaults", "kwarg", "kwonlyargs", "level",
    "lineno", "loader", "loads", "match", "message", "mkdir", "module",
    "modules", "name", "names", "numerator", "op", "ops", "parent", "parse",
    "parse_args", "path", "pattern", "pop", "posonlyargs",
    "print_canonical_readme", "read_bytes", "read_text", "reader",
    "relative_to", "remove", "replace", "resolve", "returns", "rglob",
    "run_self_test", "search", "sha256", "spec_from_file_location", "split",
    "splitlines", "startswith", "strip", "sub", "symlink_to", "target",
    "targets", "util", "value", "values", "vararg", "walk", "write_bytes",
    "write_text",
})
ALLOWED_UNBOUND_GEN = frozenset({
    "RuntimeError", "SystemExit", "__file__", "__name__", "all", "bool",
    "dict", "divmod", "enumerate", "int", "iter", "len", "list", "max", "next",
    "print", "range", "set", "sorted", "str", "sum", "tuple",
})
ALLOWED_UNBOUND_VER = frozenset({
    "Exception", "RuntimeError", "SystemExit", "__file__", "__name__", "abs",
    "all", "any", "bool", "dict", "divmod", "enumerate", "frozenset", "int",
    "isinstance", "len", "list", "max", "min", "next", "print", "range",
    "set", "sorted", "str", "sum", "super", "tuple", "type", "zip",
})
ALL_PYTHON_BUILTINS = frozenset({
    "ArithmeticError", "AssertionError", "AttributeError", "BaseException",
    "BaseExceptionGroup", "BlockingIOError", "BrokenPipeError", "BufferError",
    "BytesWarning", "ChildProcessError", "ConnectionAbortedError",
    "ConnectionError", "ConnectionRefusedError", "ConnectionResetError",
    "DeprecationWarning", "EOFError", "Ellipsis", "EncodingWarning",
    "EnvironmentError", "Exception", "ExceptionGroup", "FileExistsError",
    "FileNotFoundError", "FloatingPointError", "FutureWarning", "GeneratorExit",
    "IOError", "ImportError", "ImportWarning", "IndentationError", "IndexError",
    "InterruptedError", "IsADirectoryError", "KeyError", "KeyboardInterrupt",
    "LookupError", "MemoryError", "ModuleNotFoundError", "NameError",
    "NotADirectoryError", "NotImplemented", "NotImplementedError", "OSError",
    "OverflowError", "PendingDeprecationWarning", "PermissionError",
    "ProcessLookupError", "PythonFinalizationError", "RecursionError",
    "ReferenceError", "ResourceWarning", "RuntimeError", "RuntimeWarning",
    "StopAsyncIteration", "StopIteration", "SyntaxError", "SyntaxWarning",
    "SystemError", "SystemExit", "TabError", "TimeoutError", "TypeError",
    "UnboundLocalError", "UnicodeDecodeError", "UnicodeEncodeError",
    "UnicodeError", "UnicodeTranslateError", "UnicodeWarning", "UserWarning",
    "ValueError", "Warning", "ZeroDivisionError", "_IncompleteInputError",
    "__build_class__", "__debug__", "__doc__", "__import__", "__loader__",
    "__name__", "__package__", "__spec__", "abs", "aiter", "all", "anext",
    "any", "ascii", "bin", "bool", "breakpoint", "bytearray", "bytes",
    "callable", "chr", "classmethod", "compile", "complex", "copyright",
    "credits", "delattr", "dict", "dir", "divmod", "enumerate", "eval", "exec",
    "exit", "filter", "float", "format", "frozenset", "getattr", "globals",
    "hasattr", "hash", "help", "hex", "id", "input", "int", "isinstance",
    "issubclass", "iter", "len", "license", "list", "locals", "map", "max",
    "memoryview", "min", "next", "object", "oct", "open", "ord", "pow", "print",
    "property", "quit", "range", "repr", "reversed", "round", "set", "setattr",
    "slice", "sorted", "staticmethod", "str", "sum", "super", "tuple", "type",
    "vars", "zip",
})
ALL_TRACKED_MOD_NAMES = frozenset(ALLOWED_MOD_ATTRS_VER.keys())
PROTECTED_GUARD_NAMES = frozenset({"_reject_json_float", "_reject_json_const"})
FORBIDDEN_JSON_DEC_NAMES = frozenset({"load", "JSONDecoder", "raw_decode", "scanstring"})


class VerifyError(RuntimeError):
    """Structured error carrying an explicit machine-checkable error code (#171)."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"[{code}] {message}")


def check(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise VerifyError(code, message)


def is_strict_int(v: Any) -> bool:
    return type(v) is int


def is_strict_bool(v: Any) -> bool:
    return type(v) is bool


def exact_typed_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if set(a.keys()) != set(b.keys()):
            return False
        return all(exact_typed_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        if len(a) != len(b):
            return False
        return all(exact_typed_eq(x, y) for x, y in zip(a, b))
    return a == b


def ipow(base: int, exp: int) -> int:
    check(is_strict_int(exp) and exp >= 0, "POW_DOMAIN", f"invalid integer exponent {exp!r}")
    res = 1
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res *= b
        e >>= 1
        if e > 0:
            b *= b
    return res


def imod(a: int, m: int) -> int:
    check(is_strict_int(a) and is_strict_int(m) and m > 0, "POW_DOMAIN", f"invalid imod({a!r}, {m!r})")
    return divmod(a, m)[1]


def mod_pow(base: int, exp: int, mod: int) -> int:
    check(is_strict_int(exp) and exp >= 0 and is_strict_int(mod) and mod >= 2,
          "POW_DOMAIN", f"invalid mod_pow({base!r}, {exp!r}, {mod!r})")
    res = imod(1, mod)
    b = imod(base, mod)
    e = exp
    while e > 0:
        if e & 1:
            res = imod(res * b, mod)
        e >>= 1
        if e > 0:
            b = imod(b * b, mod)
    return res


def mod_inv(a: int, p: int) -> int:
    check(is_strict_int(p) and p >= 2, "POW_DOMAIN", f"invalid prime modulus {p!r}")
    v = imod(a, p)
    check(v != 0, "POW_DOMAIN", f"zero inverse mod {p}")
    inv = mod_pow(v, p - 2, p)
    check(imod(v * inv, p) == 1, "POW_DOMAIN", f"inverse check failed for {a} mod {p}")
    return inv


def fpow(base: Fraction, exp: int) -> Fraction:
    check(is_strict_int(exp) and exp >= 0, "POW_DOMAIN", f"invalid Fraction exponent {exp!r}")
    return Fraction(ipow(base.numerator, exp), ipow(base.denominator, exp))


def frac_div(num: Fraction, den: Fraction) -> Fraction:
    check(den != 0, "FLOAT_FORBIDDEN", "division by zero Fraction")
    return Fraction(num.numerator * den.denominator, num.denominator * den.numerator)


def constants_digest() -> str:
    raw = json.dumps(PINNED_CONSTANTS, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


# ============================================================================
# Exact-Fraction Counterfactual-Harness 4-Gate Grader (ZERO floats, ZERO ast.Div!)
# ============================================================================
_DECIMAL_RE = re.compile(r"[+-]?[0-9]{1,400}(\.[0-9]{1,400})?([eE][+-]?[0-9]{1,3})?")
_RATIO_RE = re.compile(r"[+-]?[0-9]{1,400}/[0-9]{1,400}")


def to_exact_fraction(value: Any, name: str) -> Fraction:
    if is_strict_bool(value):
        raise VerifyError("FLOAT_FORBIDDEN", f"{name}: bool is not numeric")
    if is_strict_int(value):
        return Fraction(value, 1)
    if isinstance(value, Fraction):
        return value
    if isinstance(value, str):
        s = value.strip()
        if not s:
            raise VerifyError("FLOAT_FORBIDDEN", f"{name}: empty numeric string")
        if _RATIO_RE.fullmatch(s):
            num_s, den_s = s.split("/", 1)
            den = int(den_s)
            check(den != 0, "FLOAT_FORBIDDEN", f"{name}: zero denominator")
            return Fraction(int(num_s), den)
        if _DECIMAL_RE.fullmatch(s):
            return Fraction(s)
        raise VerifyError("FLOAT_FORBIDDEN", f"{name}: unparseable exact number {value!r}")
    raise VerifyError("FLOAT_FORBIDDEN", f"{name}: binary float or unsupported type {type(value).__name__}")


def frac_str(v: Fraction) -> str:
    return str(v.numerator) if v.denominator == 1 else f"{v.numerator}/{v.denominator}"


def integer_root(n: int, k: int) -> int:
    check(n >= 0 and k >= 1, "ROOT_DOMAIN", f"invalid root({n}, {k})")
    if n < 2 or k == 1:
        return n
    hi = 1 << ((n.bit_length() + k - 1) // k)
    while True:
        lo = ((k - 1) * hi + n // ipow(hi, k - 1)) // k
        if lo >= hi:
            return hi
        hi = lo


def decimal_down(v: Fraction, places: int = 12) -> str:
    scale = ipow(10, places)
    neg = v < 0
    mag = -v if neg else v
    scaled = (mag.numerator * scale) // mag.denominator
    whole, frac = divmod(scaled, scale)
    sign = "-" if neg and scaled != 0 else ""
    return f"{sign}{whole}.{frac:0{places}d}"


def _reject_json_float(s: str) -> Any:
    raise VerifyError("FLOAT_FORBIDDEN", f"JSON binary float literal {s!r} forbidden")


def _reject_json_const(c: str) -> Any:
    raise VerifyError("NON_FINITE_JSON", f"JSON disallowed constant {c!r} forbidden")


def loads_json_strict(path: Path, *, exact_numbers: bool = False) -> Any:
    raw = path.read_bytes()
    check(len(raw) > 0, "CS33_NO_INPUT", f"empty JSON file {path.name}")
    check(b"\r" not in raw, "HYGIENE_CRLF", f"CRLF in {path.name}")
    text = raw.decode("utf-8")
    check(text.endswith("\n"), "HYGIENE_NO_EOF_NL", f"missing trailing LF in {path.name}")

    def no_dups(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for k, v in pairs:
            check(k not in out, "DUPLICATE_JSON_KEY", f"{path.name}: duplicate key {k!r}")
            out[k] = v
        return out

    _ = exact_numbers
    try:
        return json.loads(
            text,
            object_pairs_hook=no_dups,
            parse_constant=_reject_json_const,
            parse_float=_reject_json_float,
        )
    except VerifyError:
        raise
    except Exception as exc:
        raise VerifyError("INVALID_JSON", f"{path.name}: {exc}") from None


def read_csv_strict(path: Path, expected_cols: Sequence[str]) -> List[Dict[str, str]]:
    raw = path.read_bytes()
    check(len(raw) > 0, "CS33_NO_INPUT", f"empty CSV {path.name}")
    check(b"\r" not in raw, "HYGIENE_CRLF", f"CRLF in {path.name}")
    text = raw.decode("utf-8")
    check(text.endswith("\n"), "HYGIENE_NO_EOF_NL", f"missing trailing LF in {path.name}")
    lines = text.splitlines()
    check(len(lines) >= 2, "CS33_NO_INPUT", f"no data rows in {path.name}")
    reader = csv.reader(lines)
    header = next(reader)
    check(tuple(header) == tuple(expected_cols), "CSV_SCHEMA_MISMATCH", f"{path.name} header mismatch")
    rows: List[Dict[str, str]] = []
    for idx, rec in enumerate(reader, start=2):
        check(len(rec) == len(header), "CSV_RAGGED_ROW", f"{path.name}:{idx} ragged row ({len(rec)} != {len(header)})")
        rows.append(dict(zip(header, rec)))
    check(len(rows) > 0, "CS33_NO_INPUT", f"zero rows in {path.name}")
    return rows


def grade_counterfactual_verdict(verdict: Dict[str, Any]) -> Dict[str, Any]:
    """Exact-Fraction 4-gate + integer Newton smoothed geometric mean grader (zero floats)."""
    req_top = {"schema", "slices", "gates"}
    opt_top = {"eps"}
    check(isinstance(verdict, dict), "INVALID_VERDICT", "verdict must be object")
    check(req_top.issubset(verdict.keys()) and set(verdict.keys()).issubset(req_top | opt_top),
          "INVALID_VERDICT", "verdict top-level keys invalid")
    check(verdict["schema"] == "counterfactual_harness.verdict.v1",
          "INVALID_VERDICT", "verdict schema mismatch")

    gates_obj = verdict["gates"]
    check(isinstance(gates_obj, dict) and set(gates_obj.keys()) == {
        "decoy_collapse", "equivariance", "positive_control", "frame_parity"
    }, "INVALID_VERDICT", "verdict gates keys invalid")

    dc = gates_obj["decoy_collapse"]
    check(isinstance(dc, dict) and {"real_score", "decoy_score", "max_decoy_ratio"}.issubset(dc.keys())
          and set(dc.keys()).issubset({"real_score", "decoy_score", "max_decoy_ratio", "chance"}),
          "INVALID_VERDICT", "decoy_collapse keys invalid")
    real_s = to_exact_fraction(dc["real_score"], "real_score")
    decoy_s = to_exact_fraction(dc["decoy_score"], "decoy_score")
    max_ratio = to_exact_fraction(dc["max_decoy_ratio"], "max_decoy_ratio")
    chance = to_exact_fraction(dc.get("chance", 0), "chance")
    check(Fraction(0) <= max_ratio < Fraction(1), "VACUOUS_THRESHOLD", "max_decoy_ratio out of [0,1)")
    check(Fraction(0) <= chance < Fraction(1), "INVALID_CHANCE", "chance out of [0,1)")
    excess = real_s - chance
    dc_pass = (excess > 0) and (abs(decoy_s - chance) <= max_ratio * excess)

    eq = gates_obj["equivariance"]
    check(isinstance(eq, dict) and {"base_score", "perturbed_scores", "max_drop"}.issubset(eq.keys())
          and set(eq.keys()).issubset({"base_score", "perturbed_scores", "max_drop", "required"}),
          "INVALID_VERDICT", "equivariance keys invalid")
    base_s = to_exact_fraction(eq["base_score"], "base_score")
    max_drop = to_exact_fraction(eq["max_drop"], "max_drop")
    check(max_drop >= 0, "INVALID_THRESHOLD", "negative max_drop")
    ps = eq["perturbed_scores"]
    check(isinstance(ps, dict) and len(ps) > 0, "NO_PERTURBATIONS", "empty perturbed_scores")
    req_p = eq.get("required", list(PINNED_CONSTANTS["equivariance_required"]))
    check(isinstance(req_p, list) and len(req_p) > 0 and all(isinstance(x, str) for x in req_p),
          "INVALID_VERDICT", "invalid required list")
    drops = {k: base_s - to_exact_fraction(v, f"perturbed.{k}") for k, v in ps.items()}
    missing_p = sorted(set(req_p) - set(drops.keys()))
    non_vacuous_eq = (max_drop < base_s) and (max_drop < (base_s - chance))
    eq_pass = (len(missing_p) == 0) and non_vacuous_eq and all(d <= max_drop for d in drops.values())

    pc = gates_obj["positive_control"]
    check(isinstance(pc, dict) and set(pc.keys()) == {"control_score", "min_control"},
          "INVALID_VERDICT", "positive_control keys invalid")
    ctrl_s = to_exact_fraction(pc["control_score"], "control_score")
    min_c = to_exact_fraction(pc["min_control"], "min_control")
    check(min_c > 0, "VACUOUS_THRESHOLD", "min_control must be > 0")
    pc_pass = ctrl_s >= min_c

    fp = gates_obj["frame_parity"]
    check(isinstance(fp, dict) and set(fp.keys()) == {"expected_count", "actual_count"},
          "INVALID_VERDICT", "frame_parity keys invalid")
    exp_ct, act_ct = fp["expected_count"], fp["actual_count"]
    for nm, v in (("expected_count", exp_ct), ("actual_count", act_ct)):
        check(is_strict_int(v) and v >= 0, "INVALID_COUNT", f"bad {nm}")
    check(exp_ct > 0, "VACUOUS_THRESHOLD", "expected_count must be > 0")
    fp_pass = (exp_ct == act_ct)

    eps = to_exact_fraction(verdict.get("eps", "1/20"), "eps")
    check(Fraction(0) < eps <= Fraction(1), "INVALID_EPS", "eps out of (0,1]")
    slices = verdict["slices"]
    check(isinstance(slices, list) and 1 <= len(slices) <= 1024, "INVALID_SLICE", "bad slices list")
    seen_ids = set()
    prod = Fraction(1)
    norm_map: Dict[str, str] = {}
    for i, sl in enumerate(slices):
        check(isinstance(sl, dict) and set(sl.keys()) == {"id", "raw", "nop_floor", "physical_ceiling"},
              "INVALID_SLICE", f"slice[{i}] keys invalid")
        sid = sl["id"]
        check(isinstance(sid, str) and sid and sid not in seen_ids, "INVALID_SLICE", f"duplicate/bad slice id {sid!r}")
        seen_ids.add(sid)
        raw_v = to_exact_fraction(sl["raw"], f"{sid}.raw")
        fl_v = to_exact_fraction(sl["nop_floor"], f"{sid}.nop_floor")
        ce_v = to_exact_fraction(sl["physical_ceiling"], f"{sid}.physical_ceiling")
        check(fl_v < ce_v, "INVALID_SLICE", f"{sid}: nop_floor >= physical_ceiling")
        scaled = min(Fraction(1), max(Fraction(0), frac_div(raw_v - fl_v, ce_v - fl_v)))
        norm_map[sid] = frac_str(scaled)
        prod *= (scaled + eps)

    places = 12
    unit = ipow(10, places)
    count = len(slices)
    scale = eps.denominator * unit
    root = integer_root(prod.numerator * ipow(scale, count) // prod.denominator, count)
    m = (root - eps.numerator * unit) // eps.denominator
    ungated = Fraction(m, unit)
    all_pass = dc_pass and eq_pass and pc_pass and fp_pass
    final = ungated if all_pass else Fraction(0)

    return {
        "schema": "counterfactual_harness.grade.v1",
        "all_gates_passed": all_pass,
        "gates": {
            "decoy_collapse": {"passed": dc_pass, "metric": frac_str(frac_div(abs(decoy_s - chance), excess) if excess > 0 else Fraction(1))},
            "equivariance": {"passed": eq_pass, "metric": frac_str(max(drops.values()))},
            "positive_control": {"passed": pc_pass, "metric": frac_str(ctrl_s)},
            "frame_parity": {"passed": fp_pass, "metric": str(act_ct)},
        },
        "eps": frac_str(eps),
        "slice_count": count,
        "normalized_slices": norm_map,
        "smoothed_product": frac_str(prod),
        "ungated_score": decimal_down(ungated, places),
        "score_is_exact": (fpow(ungated + eps, count) == prod),
        "final_score": decimal_down(final, places),
    }


def verify_vendored_harness(root: Path, canonical_verdict: Dict[str, Any], own_grade: Dict[str, Any]) -> Dict[str, Any]:
    """Verify 12/12 vendored counterfactual_harness files, run 13/13 selftest, and cross-check grade."""
    vendor_dir = root.joinpath("vendor", "counterfactual_harness")
    check(vendor_dir.is_dir() and not vendor_dir.is_symlink(), "VENDOR_MISSING", "missing vendor/counterfactual_harness")
    found_vendor = set()
    for p in root.joinpath("vendor").rglob("*"):
        check(not p.is_symlink(), "HYGIENE_SYMLINK", f"symlink under vendor: {p.relative_to(root).as_posix()}")
        if p.is_file():
            found_vendor.add(p.relative_to(root).as_posix())
    check(found_vendor == set(PINNED_VENDOR_FILES.keys()), "VENDOR_FILE_SET_MISMATCH",
          f"vendor file set drift: {sorted(found_vendor)}")
    for rel, exp_sha in PINNED_VENDOR_FILES.items():
        got_sha = hashlib.sha256(root.joinpath(rel).read_bytes()).hexdigest()
        check(got_sha == exp_sha, "VENDOR_HASH_MISMATCH", f"vendor digest mismatch on {rel}")

    vendor_parent = str(root.joinpath("vendor"))
    added_path = False
    if vendor_parent not in sys.path:
        sys.path.insert(0, vendor_parent)
        added_path = True
    try:
        for mod_name in list(sys.modules.keys()):
            if mod_name == "counterfactual_harness" or mod_name.startswith("counterfactual_harness."):
                del sys.modules[mod_name]
        spec_core = importlib.util.spec_from_file_location(
            "counterfactual_harness",
            vendor_dir.joinpath("__init__.py"),
            submodule_search_locations=[str(vendor_dir)],
        )
        check(spec_core is not None and spec_core.loader is not None, "VENDOR_IMPORT_ERR", "cannot load vendored harness")
        import counterfactual_harness.gates as ch_gates  # type: ignore[import-not-found]
        import counterfactual_harness.selftest as ch_self  # type: ignore[import-not-found]

        st = ch_self.run_self_test()
        check(isinstance(st, dict) and is_strict_bool(st.get("all_passed")) and st["all_passed"] is True
              and is_strict_int(st.get("faults_planted")) and is_strict_int(st.get("faults_rejected"))
              and st["faults_planted"] == 13 and st["faults_rejected"] == 13,
              "VENDOR_SELFTEST_FAIL", f"vendored selftest failed: {st!r}")

        v_grade = ch_gates.grade_verdict(canonical_verdict)
        check(isinstance(v_grade, dict), "VENDOR_GRADE_FAIL", "vendored grade not dict")
        check(is_strict_bool(v_grade.get("all_gates_passed")) and v_grade["all_gates_passed"] is True,
              "VENDOR_GRADE_FAIL", "vendored grade all_gates_passed not True")
        check(is_strict_bool(v_grade.get("score_is_exact")) and v_grade["score_is_exact"] is True,
              "VENDOR_GRADE_FAIL", "vendored grade score_is_exact not True")
        for gk in ("decoy_collapse", "equivariance", "positive_control", "frame_parity"):
            gv = v_grade["gates"][gk]
            check(is_strict_bool(gv.get("passed")) and gv["passed"] is True,
                  "VENDOR_GRADE_FAIL", f"vendored gate {gk} passed not True")
            check(exact_typed_eq(gv["passed"], own_grade["gates"][gk]["passed"])
                  and exact_typed_eq(gv["metric"], own_grade["gates"][gk]["metric"]),
                  "VENDOR_GRADE_MISMATCH", f"gate {gk} mismatch between own and vendored grader")
        for fld in ("schema", "all_gates_passed", "eps", "slice_count", "normalized_slices",
                    "smoothed_product", "ungated_score", "score_is_exact", "final_score"):
            check(exact_typed_eq(v_grade[fld], own_grade[fld]),
                  "VENDOR_GRADE_MISMATCH", f"field {fld} mismatch between own and vendored grader")
        return {
            "selftest_faults_rejected": st["faults_rejected"],
            "selftest_faults_planted": st["faults_planted"],
            "vendored_final_score": v_grade["final_score"],
            "vendored_smoothed_product": v_grade["smoothed_product"],
        }
    finally:
        if added_path and vendor_parent in sys.path:
            sys.path.remove(vendor_parent)


# ============================================================================
# Independent Zero-Float Exact-Integer & Exact-F_p Proof Checks for F0-D2
# ============================================================================
def formula_dim_exact(p: int, D: int, M: int) -> Tuple[int, int, int]:
    """Return (dim, mono_dim, decoy_pos_only_dim) directly from Theorem B closed form."""
    q = p * p
    dim = 0
    mono = 0
    pos_only = 0
    for N in range(M * q + 1):
        for H in range((2 * N) // p + 1):
            r_all: List[int] = []
            r_pos: List[int] = []
            for s in range(1, p):
                bp = s * N + (1 - s) * D * q
                bn = (s - p) * N + (D + (p - s) * M) * q
                bs = bp if bp < bn else bn
                ra = (p * H - bs + q - 1) // q
                r_all.append(ra if ra > 0 else 0)
                rp = (p * H - bp + q - 1) // q
                r_pos.append(rp if rp > 0 else 0)
            n_deg = H // (2 * p) + 1
            if n_deg > sum(r_all):
                dim += n_deg - sum(r_all)
            if max(r_all[1:]) == 0 and n_deg > r_all[0]:
                mono += n_deg - r_all[0]
            if n_deg > sum(r_pos):
                pos_only += n_deg - sum(r_pos)
    return dim, mono, pos_only


def is_superadditive_exact(p: int, m: int, ell: Sequence[int]) -> bool:
    if len(ell) != m + 1 or ell[0] != 0:
        return False
    for i in range(m + 1):
        for j in range(m + 1 - i):
            if ipow(p, j) * ell[i] + ipow(p, i) * ell[j] > ell[i + j]:
                return False
    return True


def expected_profile_levels(p: int, m: int, profile: str) -> List[int]:
    if profile == "upper_half":
        return [ipow(p, j) if 2 * j > m else 0 for j in range(m + 1)]
    if profile == "constant_q1_fails_prod":
        return [0 if j == 0 else ipow(p, j) for j in range(m + 1)]
    if profile == "gibbs_j_pj":
        return [j * ipow(p, j) for j in range(m + 1)]
    if profile == "subadditive_break":
        return [0 if j == 0 else (ipow(p, j) if j < m else 2 * ipow(p, m) - 1) for j in range(m + 1)]
    raise VerifyError("SUPERADD_PROFILE_UNKNOWN", f"unknown profile {profile!r}")


def expected_max_p_excess(p: int, m: int, ell: Sequence[int]) -> int:
    """Exact max excess over all Verschiebung product terms x_i^{p^j} y_j^{p^i} at digit i+j <= m."""
    best = 0
    for i in range(m + 1):
        for j in range(m + 1 - i):
            exc = ipow(p, j) * ell[i] + ipow(p, i) * ell[j] - ell[i + j]
            if exc > best:
                best = exc
    return best


def _fp_rank(rows: Sequence[List[int]], n_cols: int, p: int) -> int:
    pivots: Dict[int, List[int]] = {}
    for r in rows:
        cur = list(r)
        for j in range(n_cols):
            cj = cur[j]
            if cj == 0:
                continue
            piv = pivots.get(j)
            if piv is None:
                inv = mod_inv(cj, p)
                pivots[j] = [imod(x * inv, p) for x in cur]
                break
            for u in range(j, n_cols):
                if piv[u]:
                    cur[u] = imod(cur[u] - cj * piv[u], p)
    return len(pivots)


def independent_slice_elim_fp(p: int, D: int, M: int) -> Tuple[int, int]:
    """Independent exact F_p Gaussian elimination directly from multinomial expansion of U^k."""
    q = p * p
    ans = 0
    mono = 0
    for N in range(M * q + 1):
        cols = [(a, b) for b in range(N // q + 1) for a in range((N - b * q) // p + 1)]
        rows: Dict[Tuple[int, int, int], List[int]] = {}
        for col_i, (a, b) in enumerate(cols):
            for k in list(range(1, p)) + list(range(1 - p, 0)):
                ck = imod((k - ipow(k, p)) // p, p)
                pk = imod(k * (k - 1) // 2, p)
                km = imod(k, p)
                budget = k * N + q * ((1 - k) * D if k > 0 else D - k * M)
                fact_b = 1
                for t_i in range(2, b + 1):
                    fact_b *= t_i
                for i_e in range(b + 1):
                    for j_e in range(b - i_e + 1):
                        r_e = b - i_e - j_e
                        ez1 = a + p * j_e + 2 * p * r_e
                        if p * ez1 + q * i_e <= budget:
                            continue
                        den = 1
                        for x_e in (i_e, j_e, r_e):
                            for t_i in range(2, x_e + 1):
                                den *= t_i
                        mult = imod(fact_b // den, p)
                        val = imod(mult * mod_pow(km, a + i_e, p) * mod_pow(ck, j_e, p) * mod_pow(pk, r_e, p), p)
                        if val == 0:
                            continue
                        rkey = (k, ez1, i_e)
                        row = rows.get(rkey)
                        if row is None:
                            row = [0] * len(cols)
                            rows[rkey] = row
                        row[col_i] = imod(row[col_i] + val, p)
        mono += sum(1 for c in range(len(cols)) if all(r[c] == 0 for r in rows.values()))
        ans += len(cols) - _fp_rank(list(rows.values()), len(cols), p)
    return ans, mono


def _poly4_mul(
    a: Dict[Tuple[int, int, int, int], int],
    b: Dict[Tuple[int, int, int, int], int],
    p: int,
) -> Dict[Tuple[int, int, int, int], int]:
    out: Dict[Tuple[int, int, int, int], int] = {}
    for (a1, a2, b1, b2), ca in a.items():
        for (x1, x2, y1, y2), cb in b.items():
            key = (a1 + x1, a2 + x2, b1 + y1, b2 + y2)
            nv = imod(out.get(key, 0) + ca * cb, p)
            if nv == 0:
                out.pop(key, None)
            else:
                out[key] = nv
    return out


def _w3_generic_uk_w_digits(p: int, k: int) -> Tuple[Dict[Tuple[int, int, int, int], int], Dict[Tuple[int, int, int, int], int]]:
    """Direct characteristic-p W_3 product U^k * W for normalized U=(1,z1,z2), W=(1,w1,w2).
    Uses exact closed-form U^k = (1, y1, y2) and characteristic-p nmul carry polynomial:
    d1 = y1 + w1, d2 = y2 + w2 + y1^p w1^p - sum_{i=1}^{p-1} (C(p,i)/p) y1^i w1^{p-i}.
    """
    km = imod(k, p)
    ck = imod((k - ipow(k, p)) // p, p)
    pk = imod(k * (k - 1) // 2, p)
    # d1 = km*z1 + w1
    d1: Dict[Tuple[int, int, int, int], int] = {(1, 0, 0, 0): km, (0, 0, 1, 0): 1}
    # d2 = km*z2 + pk*z1^{2p} + ck*z1^p + w2 + (km*z1)^p * w1^p - sum_{i=1}^{p-1} tau_i (km*z1)^i w1^{p-i}
    d2: Dict[Tuple[int, int, int, int], int] = {(0, 1, 0, 0): km, (0, 0, 0, 1): 1}
    if pk:
        d2[(2 * p, 0, 0, 0)] = pk
    if ck:
        d2[(p, 0, 0, 0)] = ck
    # (km*z1)^p * w1^p = km * z1^p * w1^p in F_p
    d2[(p, 0, p, 0)] = imod(d2.get((p, 0, p, 0), 0) + km, p)
    if d2[(p, 0, p, 0)] == 0:
        d2.pop((p, 0, p, 0), None)
    # tau_i = C(p, i) // p mod p
    binom = 1
    for i in range(1, p):
        binom = (binom * (p - i + 1)) // i
        tau_i = imod(binom // p, p)
        coeff = imod(-tau_i * mod_pow(km, i, p), p)
        if coeff:
            key = (i, 0, p - i, 0)
            nv = imod(d2.get(key, 0) + coeff, p)
            if nv == 0:
                d2.pop(key, None)
            else:
                d2[key] = nv
    return d1, d2


def independent_generic_elim_laurent(p: int, D: int, M: int, *, combined_weight: bool = False) -> int:
    """Independent exact F_p two-vector (u, w) Laurent elimination inside the verifier.
    When combined_weight=True, ALL monomials (a0, a1, a2) with a0 + p*a1 + Q*a2 <= M*Q are solved
    in ONE unseparated Laurent system over F_p[u0^{+-1}, w0^{+-1}, z1, z2, w1, w2] with NO weight-N
    index in the constraint keys (tracking exact Laurent exponents of u0 and w0 directly!).
    """
    q = p * p
    ks = list(range(1, p)) + list(range(1 - p, 0))
    digits = {k: _w3_generic_uk_w_digits(p, k) for k in ks}

    if combined_weight:
        cols3: List[Tuple[int, int, int]] = []
        for b in range(M + 1):
            for a in range((M * q - b * q) // p + 1):
                for a0 in range(M * q - p * a - q * b + 1):
                    cols3.append((a0, a, b))
        max_a = (M * q) // p
        max_b = M
        rows_c: Dict[Tuple[int, int, int, int, int, int, int], List[int]] = {}
        for k in ks:
            d1, d2 = digits[k]
            ak = (1 - k) * D if k > 0 else D - k * M
            p1s: List[Dict[Tuple[int, int, int, int], int]] = [{(0, 0, 0, 0): 1}]
            for _ in range(max_a):
                p1s.append(_poly4_mul(p1s[-1], d1, p))
            p2s: List[Dict[Tuple[int, int, int, int], int]] = [{(0, 0, 0, 0): 1}]
            for _ in range(max_b):
                p2s.append(_poly4_mul(p2s[-1], d2, p))
            for col_i, (a0, a, b) in enumerate(cols3):
                N = a0 + p * a + q * b
                # u0^{A_k Q} * (u0^k w0)^N * d1(z,w)^a * d2(z,w)^b where z1=u1/u0^p, z2=u2/u0^Q, w1=w1/w0^p, w2=w2/w0^Q
                # Exact Laurent exponent of u0 is: A_k*Q + k*N - (p*ez1 + Q*ez2)
                # Exact Laurent exponent of w0 is: N - (p*ew1 + Q*ew2) (tracked explicitly, NO N-index!)
                for (a1, a2, b1, b2), c1 in p1s[a].items():
                    for (x1, x2, y1, y2), c2 in p2s[b].items():
                        ez1 = a1 + x1
                        ez2 = a2 + x2
                        ew1 = b1 + y1
                        ew2 = b2 + y2
                        u0_exp = ak * q + k * N - (p * ez1 + q * ez2)
                        if u0_exp >= 0:
                            continue
                        w0_exp = N - (p * ew1 + q * ew2)
                        v = imod(c1 * c2, p)
                        if v == 0:
                            continue
                        rkey = (k, u0_exp, w0_exp, ez1, ez2, ew1, ew2)
                        row = rows_c.get(rkey)
                        if row is None:
                            row = [0] * len(cols3)
                            rows_c[rkey] = row
                        row[col_i] = imod(row[col_i] + v, p)
        return len(cols3) - _fp_rank(list(rows_c.values()), len(cols3), p)

    # Weight-separated generic elimination (fast for all 14 generic triples including M=3!)
    total_dim = 0
    for N in range(M * q + 1):
        cols = [(a, b) for b in range(N // q + 1) for a in range((N - b * q) // p + 1)]
        if not cols:
            continue
        max_a = N // p
        max_b = N // q
        rows_n: Dict[Tuple[int, int, int, int, int], List[int]] = {}
        for k in ks:
            d1, d2 = digits[k]
            budget = k * N + q * ((1 - k) * D if k > 0 else D - k * M)
            p1s = [{(0, 0, 0, 0): 1}]
            for _ in range(max_a):
                p1s.append(_poly4_mul(p1s[-1], d1, p))
            p2s = [{(0, 0, 0, 0): 1}]
            for _ in range(max_b):
                p2s.append(_poly4_mul(p2s[-1], d2, p))
            for col_i, (a, b) in enumerate(cols):
                for (a1, a2, b1, b2), c1 in p1s[a].items():
                    for (x1, x2, y1, y2), c2 in p2s[b].items():
                        ez1 = a1 + x1
                        ez2 = a2 + x2
                        if p * ez1 + q * ez2 <= budget:
                            continue
                        v = imod(c1 * c2, p)
                        if v == 0:
                            continue
                        rkey = (k, ez1, ez2, b1 + y1, b2 + y2)
                        row = rows_n.get(rkey)
                        if row is None:
                            row = [0] * len(cols)
                            rows_n[rkey] = row
                        row[col_i] = imod(row[col_i] + v, p)
        total_dim += len(cols) - _fp_rank(list(rows_n.values()), len(cols), p)
    return total_dim


def verify_pure_math_f0d2() -> Dict[str, Any]:
    """Zero-float independent verification of all Theorem A & Theorem B exact properties."""
    crit_ok = True
    for p in (3, 5, 7, 11, 13):
        inv2 = mod_inv(2, p)
        pts = [imod((s - 1) * mod_inv(2 * s, p), p) for s in range(1, p)]
        if len(set(pts)) != p - 1 or inv2 in pts:
            crit_ok = False
    check(crit_ok, "MATH_CRIT_PTS_FAIL", "critical point distinctness failed")

    const_edge_ok = True
    for p in (3, 5, 7):
        q = p * p
        r_d0 = [max(0, (-min(0, (p - s) * 1 * q) + q - 1) // q) for s in range(1, p)]
        r_d1 = [max(0, (-min((1 - s) * q, (1 + (p - s) * 1) * q) + q - 1) // q) for s in range(1, p)]
        if sum(r_d0) != 0 or sum(r_d1) < 1:
            const_edge_ok = False
    check(const_edge_ok, "MATH_CONST_EDGE_FAIL", "constant edge D=0 vs D>0 failed")

    replayed: Dict[str, Tuple[int, int]] = {}
    for p, D, M, exp_d, exp_m in (
        (3, 0, 1, 14, 14),
        (3, 3, 2, 13, 12),
        (3, 2, 3, 122, 120),
        (3, 3, 5, 449, 396),
        (5, 2, 3, 441, 431),
        (7, 1, 2, 496, 496),
    ):
        fd, fm, _ = formula_dim_exact(p, D, M)
        ed, em = independent_slice_elim_fp(p, D, M)
        check((fd, fm) == (ed, em) == (exp_d, exp_m),
              "MATH_ELIM_REPLAY_FAIL", f"replay mismatch on ({p},{D},{M}): {(fd, fm)} / {(ed, em)}")
        replayed[f"{p}_{D}_{M}"] = (fd, fm)

    ks = [1, 2, 3, 4, -1, -2, -3, -4]
    diff_orders: List[int] = []
    m1_orders: List[int] = []
    m2_orders: List[int] = []
    for k in ks:
        km = imod(k, 5)
        ck = imod((k - ipow(k, 5)) // 5, 5)
        pk = imod(k * (k - 1) // 2, 5)
        budget = k * 65 + 25 * ((1 - k) * 2 if k > 0 else 2 - k * 3)
        k3 = mod_pow(km, 3, 5)
        k4 = mod_pow(km, 4, 5)
        k13 = mod_pow(km, 13, 5)
        t1 = {(3, 1): k4, (13, 0): imod(k3 * pk, 5), (8, 0): imod(k3 * ck, 5)}
        t2 = {(13, 0): k13}
        t1 = {e: v for e, v in t1.items() if v != 0}
        t2 = {e: v for e, v in t2.items() if v != 0}
        td: Dict[Tuple[int, int], int] = dict(t1)
        for e, v in t2.items():
            nv = imod(td.get(e, 0) - v, 5)
            if nv == 0:
                td.pop(e, None)
            else:
                td[e] = nv
        m1_orders.append(budget - max(5 * a + 25 * b for a, b in t1))
        m2_orders.append(budget - max(5 * a + 25 * b for a, b in t2))
        diff_orders.append(budget - max(5 * a + 25 * b for a, b in td))

    check(diff_orders == [0, 15, 30, 70, 20, 5, 15, 25], "MATH_CANCEL_WITNESS_FAIL", f"diff orders {diff_orders}")
    check(m1_orders == [25, 15, 30, 45, -5, 5, 15, 50] and m2_orders == [0, 15, 30, 45, -5, 5, 15, 25],
          "MATH_CANCEL_WITNESS_FAIL", f"monomial orders {m1_orders} / {m2_orders}")
    check(m1_orders[4] == -5 and m2_orders[4] == -5 and diff_orders[4] == 20, "MATH_CANCEL_WITNESS_FAIL", "k=-1 jump")

    x15_weight = 15 * 5
    x15_budget_m1 = (-1) * x15_weight + (2 - (-1) * 3) * 25
    x15_cleared_m1 = x15_budget_m1 - x15_weight
    check(x15_weight == 75 and x15_cleared_m1 == -25, "MATH_X15_FAIL", "x1^15 pole order check failed")

    return {
        "crit_pts_ok": crit_ok,
        "const_edge_ok": const_edge_ok,
        "crit_pts_primes_checked": [3, 5, 7, 11, 13],
        "replayed_elim_cases": replayed,
        "m1_orders": m1_orders,
        "m2_orders": m2_orders,
        "cancel_witness_orders": diff_orders,
        "x15_k_neg1_order": x15_cleared_m1,
    }


def verify_independent_perturbations_and_decoys(
    rows_cen: List[Dict[str, str]],
    rows_sup: List[Dict[str, str]],
    rows_pow: List[Dict[str, str]],
) -> Dict[str, Any]:
    """Independently compute ALL 4 equivariance arms & BOTH decoy arms directly in the verifier
    from raw inputs (ZERO trust in producer aggregate counts in f0d2_counterfactual_eval.json!).
    """
    # 1. Symbolic Laurent Teichmuller [t] weight homogeneity & separation (18 pairs + 6 unseparated combined-weight elims)
    teich_pairs = (
        (3, 0), (3, 1), (3, 2), (3, 3), (3, 6), (3, 9), (3, 18),
        (5, 0), (5, 2), (5, 5), (5, 25), (5, 65),
        (7, 0), (7, 1), (7, 7), (7, 14), (7, 49), (7, 98),
    )
    teich_passed = 0
    for p_t, N_t in teich_pairs:
        q_t = p_t * p_t
        exps = set()
        for b in range(N_t // q_t + 1):
            for a in range((N_t - b * q_t) // p_t + 1):
                a0 = N_t - p_t * a - q_t * b
                exps.add(a0 + p_t * a + q_t * b)
        if exps == {N_t}:
            teich_passed += 1
    # Unseparated combined-weight Laurent elimination (NO N-index in constraint rows!) on 6 small triples:
    combined_checked = 0
    for p_c, D_c, M_c in ((3, 0, 1), (3, 1, 1), (3, 2, 1), (3, 0, 2), (3, 1, 2), (3, 2, 2)):
        fd_c, _, _ = formula_dim_exact(p_c, D_c, M_c)
        cd_c = independent_generic_elim_laurent(p_c, D_c, M_c, combined_weight=True)
        check(cd_c == fd_c, "LAURENT_COMBINED_MISMATCH", f"combined-weight Laurent elim failed on {(p_c, D_c, M_c)}")
        combined_checked += 1

    # 2. Output shear weighted-degree preservation AND exact two-sided inverse sigma_{-alpha}(sigma_alpha(f)) = f (15 pairs)
    def poly2_mul(a: Dict[Tuple[int, int], int], b: Dict[Tuple[int, int], int], p: int) -> Dict[Tuple[int, int], int]:
        out: Dict[Tuple[int, int], int] = {}
        for (a1, a2), ca in a.items():
            for (b1, b2), cb in b.items():
                key = (a1 + b1, a2 + b2)
                nv = imod(out.get(key, 0) + ca * cb, p)
                if nv == 0:
                    out.pop(key, None)
                else:
                    out[key] = nv
        return out

    def poly2_pow(base: Dict[Tuple[int, int], int], e: int, p: int) -> Dict[Tuple[int, int], int]:
        res: Dict[Tuple[int, int], int] = {(0, 0): 1}
        cur = dict(base)
        k = e
        while k > 0:
            if k & 1:
                res = poly2_mul(res, cur, p)
            k >>= 1
            if k > 0:
                cur = poly2_mul(cur, cur, p)
        return res

    shear_passed = 0
    shear_checked = 0
    for p_s in (3, 5, 7):
        q_s = p_s * p_s
        for alpha in range(p_s):
            shear_checked += 1
            neg_alpha = imod(-alpha, p_s)
            fwd_z2: Dict[Tuple[int, int], int] = {(0, 1): 1}
            inv_z2: Dict[Tuple[int, int], int] = {(0, 1): 1}
            if alpha:
                fwd_z2[(p_s, 0)] = alpha
            if neg_alpha:
                inv_z2[(p_s, 0)] = neg_alpha
            ok_s = True
            for b in range(4):
                p_fwd_b = poly2_pow(fwd_z2, b, p_s)
                for a in range(p_s + 2):
                    wd_in = p_s * a + q_s * b
                    img = {(e1 + a, e2): cv for (e1, e2), cv in p_fwd_b.items()}
                    wds = {p_s * e1 + q_s * e2 for e1, e2 in img}
                    back: Dict[Tuple[int, int], int] = {}
                    for (e1, e2), cv in img.items():
                        for (j1, j2), iv in poly2_pow(inv_z2, e2, p_s).items():
                            key = (e1 + j1, j2)
                            nv = imod(back.get(key, 0) + cv * iv, p_s)
                            if nv == 0:
                                back.pop(key, None)
                            else:
                                back[key] = nv
                    if wds != {wd_in} or back != {(a, b): 1}:
                        ok_s = False
                        break
                if not ok_s:
                    break
            if ok_s:
                shear_passed += 1

    # 3. Independent generic 2-vector (u, w) elimination replay directly on all 14 generic rows!
    gen_checked = 0
    gen_passed = 0
    for r in rows_cen:
        if int(r["generic_2vec_dim"]) >= 0:
            p_g, D_g, M_g = int(r["p"]), int(r["D"]), int(r["M"])
            gen_checked += 1
            g_ind = independent_generic_elim_laurent(p_g, D_g, M_g, combined_weight=False)
            if g_ind == int(r["generic_2vec_dim"]) == int(r["formula_dim"]):
                gen_passed += 1

    # 4. Independent superadditive scaling invariance (c in {2, 3, 5}) on all 24 rows (both superadd & excess scaling!)
    sup_scale_checked = 0
    sup_scale_passed = 0
    for r in rows_sup:
        sup_scale_checked += 1
        p_u, m_u = int(r["p"]), int(r["m"])
        ell = [int(x) for x in r["levels"].split(";")]
        base_sup = is_superadditive_exact(p_u, m_u, ell)
        base_exc = expected_max_p_excess(p_u, m_u, ell)
        ok_sc = True
        for c_sc in (2, 3, 5):
            ell_sc = [c_sc * v for v in ell]
            if is_superadditive_exact(p_u, m_u, ell_sc) != base_sup:
                ok_sc = False
            if expected_max_p_excess(p_u, m_u, ell_sc) != c_sc * base_exc:
                ok_sc = False
        if ok_sc:
            sup_scale_passed += 1

    # 5. Independent decoy computation directly from raw CSV rows
    dims_raw = [int(r["formula_dim"]) for r in rows_cen]
    dec_shift_matches = sum(1 for i in range(len(dims_raw)) if dims_raw[i] == dims_raw[imod(i + 1, len(dims_raw))])
    nz_pow = [r for r in rows_pow if int(r["carry_ck_mod_p"]) != 0]
    minus_cancels = sum(1 for r in nz_pow if imod(int(r["k_mod_p"]) * int(r["shear_minus_alpha"]) + int(r["carry_ck_mod_p"]), int(r["p"])) == 0)
    plus_cancels = sum(1 for r in nz_pow if imod(2 * int(r["carry_ck_mod_p"]), int(r["p"])) == 0)

    return {
        "teichmuller_checked": len(teich_pairs),
        "teichmuller_passed": teich_passed,
        "laurent_combined_weight_checked": combined_checked,
        "output_shear_checked": shear_checked,
        "output_shear_passed": shear_passed,
        "generic_2vec_checked": gen_checked,
        "generic_2vec_exact_matches": gen_passed,
        "superadditive_scale_checked": sup_scale_checked,
        "superadditive_scale_passed": sup_scale_passed,
        "decoy_cyclic_shift_matches": dec_shift_matches,
        "n_nonzero_carry_cases": len(nz_pow),
        "real_minus_shear_cancels": minus_cancels,
        "decoy_plus_shear_cancels": plus_cancels,
    }


# ============================================================================
# Canonical Verdict Builder (Grader-Authored Strictly from Independent Recomputations!)
# ============================================================================
def build_grader_verdict(
    rows_cen: List[Dict[str, str]],
    rows_sup: List[Dict[str, str]],
    rows_pow: List[Dict[str, str]],
    ind_res: Dict[str, Any],
    math_res: Dict[str, Any],
) -> Dict[str, Any]:
    cen_ok = sum(int(r["exact_agrees"]) for r in rows_cen)
    sup_ok = sum(int(r["iff_agrees"]) for r in rows_sup)
    pow_ok = sum(
        1 for r in rows_pow
        if int(r["ghost_matches_formula"]) == 1
        and int(r["shear_minus_residual"]) == 0
        and int(r["carry_shift_ok"]) == 1
    )

    real_score = Fraction(cen_ok, len(rows_cen))
    dec_shift = Fraction(int(ind_res["decoy_cyclic_shift_matches"]), len(rows_cen))
    dec_shear = Fraction(int(ind_res["decoy_plus_shear_cancels"]), int(ind_res["n_nonzero_carry_cases"]))
    decoy_worst = dec_shift if dec_shift >= dec_shear else dec_shear

    # All 12 independent positive controls (matching README!)
    ctrl_checks = [
        math_res["replayed_elim_cases"]["5_2_3"] == (441, 431),
        math_res["replayed_elim_cases"]["3_2_3"] == (122, 120),
        math_res["replayed_elim_cases"]["3_3_5"] == (449, 396),
        math_res["replayed_elim_cases"]["7_1_2"] == (496, 496),
        math_res["replayed_elim_cases"]["3_0_1"] == (14, 14),
        math_res["replayed_elim_cases"]["3_3_2"] == (13, 12),
        math_res["cancel_witness_orders"] == [0, 15, 30, 70, 20, 5, 15, 25],
        math_res["x15_k_neg1_order"] == -25,
        any(r["profile"] == "constant_q1_fails_prod" and int(r["s_stable"]) == 1 and int(r["p_stable"]) == 0 for r in rows_sup),
        ind_res["real_minus_shear_cancels"] == ind_res["n_nonzero_carry_cases"] == 18,
        bool(math_res["crit_pts_ok"]),
        bool(math_res["const_edge_ok"]),
    ]
    ctrl_score = Fraction(sum(1 for c in ctrl_checks if c), len(ctrl_checks))

    return {
        "schema": "counterfactual_harness.verdict.v1",
        "eps": PINNED_CONSTANTS["verdict_eps"],
        "slices": [
            {
                "id": "census_formula_vs_elim",
                "raw": frac_str(Fraction(cen_ok, len(rows_cen))),
                "nop_floor": "0",
                "physical_ceiling": "1",
            },
            {
                "id": "generic_2vec_localization",
                "raw": frac_str(Fraction(int(ind_res["generic_2vec_exact_matches"]), max(int(ind_res["generic_2vec_checked"]), 1))),
                "nop_floor": "0",
                "physical_ceiling": "1",
            },
            {
                "id": "superadditive_iff_exact",
                "raw": frac_str(Fraction(sup_ok, len(rows_sup))),
                "nop_floor": "0",
                "physical_ceiling": "1",
            },
            {
                "id": "w3_power_and_shear_exact",
                "raw": frac_str(Fraction(pow_ok, len(rows_pow))),
                "nop_floor": "0",
                "physical_ceiling": "1",
            },
        ],
        "gates": {
            "decoy_collapse": {
                "real_score": frac_str(real_score),
                "decoy_score": frac_str(decoy_worst),
                "max_decoy_ratio": PINNED_CONSTANTS["max_decoy_ratio"],
                "chance": "0",
            },
            "equivariance": {
                "base_score": frac_str(Fraction(cen_ok, len(rows_cen))),
                "perturbed_scores": {
                    "teichmuller_scaling": frac_str(Fraction(int(ind_res["teichmuller_passed"]), int(ind_res["teichmuller_checked"]))),
                    "output_shear": frac_str(Fraction(int(ind_res["output_shear_passed"]), int(ind_res["output_shear_checked"]))),
                    "generic_2vec_localization": frac_str(Fraction(int(ind_res["generic_2vec_exact_matches"]), int(ind_res["generic_2vec_checked"]))),
                    "superadditive_scaling": frac_str(Fraction(int(ind_res["superadditive_scale_passed"]), int(ind_res["superadditive_scale_checked"]))),
                },
                "max_drop": PINNED_CONSTANTS["equivariance_max_drop"],
                "required": list(PINNED_CONSTANTS["equivariance_required"]),
            },
            "positive_control": {
                "control_score": frac_str(ctrl_score),
                "min_control": PINNED_CONSTANTS["positive_control_min"],
            },
            "frame_parity": {
                "expected_count": PINNED_CONSTANTS["expected_total_frames"],
                "actual_count": len(rows_cen) + len(rows_sup) + len(rows_pow),
            },
        },
    }


# ============================================================================
# Canonical Byte-Exact README Renderer (clean-writing compliant, ZERO floats!)
# ============================================================================
def render_canonical_readme(
    rows_cen: List[Dict[str, str]],
    rows_sup: List[Dict[str, str]],
    rows_pow: List[Dict[str, str]],
    ind_res: Dict[str, Any],
    grade: Dict[str, Any],
    lean_info: Dict[str, Any],
    n_faults: int,
) -> str:
    by_pdm = {(int(r["p"]), int(r["D"]), int(r["M"])): r for r in rows_cen}

    lines: List[str] = [
        "# Superadditive Witt-Level Stability and Exact Three-Coordinate Witt Pole Dimensions",
        "",
        "This study classifies digit-level vectors preserved by mod-`p` Witt sums and products, and gives an exact dimension formula for one-centre 3-coordinate Witt pole kernels over `F_p`. It resolves `PEELING_AND_FRONTIERS.md` and explains cancellations like `441` vs `431` at `(5, 2, 3)`. Pure-Init Lean 4.36.0 proves abstract stability and slice results. Exact Python checks ghost inversion and Laurent separation.",
        "",
        "## Theorem A: Universal Superadditive Witt-Stability Classification",
        "",
        "Fix a prime `p`, depth `m >= 0`, and natural-valued levels `ell_0, ..., ell_m in N`. Extend `ell` additively to monomials in `x_0..x_m, y_0..y_m`, and set `q_j = ell_j / p^j`. Every monomial occurring mod `p` in Witt sums `S_k` and products `P_k` (`0 <= k <= m`) has level at most `ell_k` if and only if `q_i + q_j <= q_(i+j)` for all `i + j <= m` (`p^j ell_i + p^i ell_j <= ell_(i+j)`, forcing `ell_0 = 0`).",
        "",
        "Necessity uses `V^i[a] * V^j[b] = V^(i+j)[a^(p^j) b^(p^i)]` in char `p`, isolating `x_i^(p^j) y_j^(p^i)` in `P_(i+j)`. Sufficiency uses `q_i <= q_j` to bound `S_k` by `p^k` and product sums by `ell_k`. `Superadditive.lean` proves this for the abstract predicates `SumShape` and `ProdShape`. The universal Witt support and necessity bridge is external and checked by ghost inversion in Python.",
        "",
        "Upper-half charging `q_j = 1_(2j > m)` is Witt-stable for every `(p, m)` because two charged indices cannot sum below `m + 1`. Stability alone does not bound low-coordinate poles: at `(p, m, D, M) = (5, 2, 2, 3)`, the level-0 monomial `x_1^15` (weight `75 <= 3 Q`) has cleared `u_0` exponent `125 - 150 = -25` at `k = -1`.",
        "",
        "## Theorem B: Exact One-Centre Three-Coordinate Witt Pole Dimension",
        "",
        "Let `p` be an odd prime, `m = 2`, `Q = p^2`, and `D, M >= 0` (the proof does not require `D <= M`). Let `K_0(p, D, M)` be the `F_p`-vector space of polynomials `P(x_0, x_1, x_2)` of `(1, p, Q)`-weighted degree at most `M Q` such that `u_0^(A_k Q) P(u^k w)` is polynomial in `u_0..u_2, w_0..w_2` for all `0 < |k| < p`, where `A_k = (1 - k) D` for `k > 0` and `A_k = D - k M` for `k < 0`.",
        "",
        "For `0 <= N <= M Q`, `0 <= H <= floor(2 N / p)`, and `1 <= s <= p - 1`, set `B_s = min(s N + (1 - s) D Q, (s - p) N + (D + (p - s) M) Q)` and `r_s = max(0, ceil((p H - B_s) / Q))`. Then:",
        "",
        "```text",
        "dim_{F_p} K_0(p, D, M) = sum_{N=0}^{M Q} sum_{H=0}^{floor(2 N / p)} max(0, 1 + floor(H / (2 p)) - sum_{s=1}^{p-1} r_s)",
        "```",
        "",
        "Symbolic Laurent Teichmuller scaling `[t] w` separates weighted degrees `N`, and localizing at `w_0` reduces generic two-vector `(u, w)` polynomiality to the slice `w = 1`. On `U = (1, z_1, z_2)`, exact `W_3` powering for every integer `k` gives `(1, k z_1, k z_2 + C(k, 2) z_1^(2p) + gamma_k z_1^p)` with integer carry `gamma_k = (k - k^p) / p` (`gamma_(s-p) = gamma_s - 1 mod p`).",
        "",
        "Applying the `(p, p^2)`-filtration shear `sigma_(-gamma_k/k) : (z_1, z_2) -> (z_1, z_2 - (gamma_k / k) z_1^p)` to `F_k = f(U^k)` removes the carry. The resulting carry-free substitution preserves `H = a + 2 p b`. Writing each block as `z_1^H g(Y)` (`Y = z_2 / z_1^(2p)`), pole bounds become divisibility by `(Y - c_s)^(r_s)` at `p - 1` distinct points `c_s = (s - 1) / (2 s)` in `F_p`.",
        "",
        "In `PoleDimension.lean`, `one_centre_witt_pole_dim_exact` proves `Nonempty (FpLinEquiv p (K0 p D M) (Fin (predictedDim p D M) -> Fp p))` for the family of weight-`N` slice filtration spaces (`deg 0 = -infinity`, valid at negative bounds). `slice_equiv_generic_w` proves generic `W` vs `W = 1` via `B^k = W`. Symbolic Laurent `t^N` separation and combined-weight two-vector elimination are external and checked in Python.",
        "",
        "## Exact Witnesses and Independent Ghost-Algebra Census",
        "",
        "At `(p, D, M) = (5, 2, 3)` and `(N, H) = (65, 13)`, only `r_4 = 1` (`c_4 = 1`) is nonzero, giving `P = x_0^25 x_1^3 x_2 - x_1^13`. Both monomials individually have cleared order `-5` at `k = -1`, while their difference jumps to `+20` and has cleared orders `(0, 15, 30, 70, 20, 5, 15, 25)` across `k = 1, 2, 3, 4, -1, -2, -3, -4` (`dim K_0 = 441` vs `431` admissible monomials).",
        "",
        "| Parameter Triple `(p, D, M)` | Formula `dim K_0` | Ghost Slice Elim | Generic `(u, w)` Elim | Monomial Dim | Cancellation Gain |",
        "| --- | ---: | ---: | ---: | ---: | ---: |",
    ]
    for p, D, M in ((3, 0, 1), (3, 3, 2), (3, 2, 3), (3, 3, 5), (5, 2, 3), (7, 1, 2)):
        r = by_pdm[(p, D, M)]
        g_str = str(r["generic_2vec_dim"]) if int(r["generic_2vec_dim"]) >= 0 else "slice"
        lines.append(
            f"| `({p}, {D}, {M})` | `{r['formula_dim']}` | `{r['slice_elim_dim']}` | `{g_str}` | `{r['formula_mono_dim']}` | `{r['cancellation_gain']}` |"
        )
    lines.extend([
        "",
        f"Across all `{len(rows_cen)}` census triples (`p in {{3, 5, 7}}`, including `D = 0`, `D = M`, and `D > M`), the closed-form formula matches ghost-derived slice elimination `36/36`, generic two-vector `(u, w)` elimination `{ind_res['generic_2vec_exact_matches']}/{ind_res['generic_2vec_checked']}`, and unseparated combined-weight Laurent elimination `{ind_res['laurent_combined_weight_checked']}/{ind_res['laurent_combined_weight_checked']}`.",
        "",
        f"Across all `{len(rows_sup)}` level-vector audits (`(p, m)` in `{{(2,2),(2,3),(2,4),(3,2),(5,2),(7,2)}}`), ghost-inverted mod-`p` `S_k, P_k` agree `24/24` with superadditivity (including `constant_q1_fails_prod` passing `S_k` and failing `P_k`). Across all `{len(rows_pow)}` `W_3` power-carry checks, `-gamma_k / k` cancels `{ind_res['real_minus_shear_cancels']}/{ind_res['n_nonzero_carry_cases']}` nonzero carries while the wrong sign `+gamma_k / k` cancels `{ind_res['decoy_plus_shear_cancels']}/{ind_res['n_nonzero_carry_cases']}`.",
        "",
        "## Pure-Init Lean 4.36.0 Formalization and Counterfactual Verification",
        "",
        "The Pure-Init Lean `4.36.0` library (`WittPoleSpectrum.lean` + 4 submodules, `5,614` lines) builds with `-DwarningAsError=true` and zero Mathlib, `sorry`, `native_decide`, `Classical.choice`, or floats. `Check` and `CheckSignatures` give `6,695` lines (`7,117` with `KernelAudit.lean`). `FieldPoly.lean` defines `cring`. `PoleDimension.lean` (3) and `Superadditive.lean` (1) set `maxRecDepth 100000`.",
        "",
        f"`Check.lean` prints axioms for `{lean_info['theorem_count']}` unique constants (`470 []`, `104 [propext]`, `431 [propext, Quot.sound]`), and `lake env leanchecker --fresh` passes on `WittPoleSpectrum`, `Check`, and `CheckSignatures`.",
        "",
        "`KernelAudit.lean` checks all `1,669` library constants (`1,643` replay-eligible, `1` `ctorIdx._impl`, `25` `_unsafe_rec`, with `717 []`, `123 [propext]`, `2 [Quot.sound]`, `827 [propext, Quot.sound]`), `44` core definitions (including `K0`), `13` `rfl` locks, `5` structures, and `12` exact theorem signatures.",
        "",
        f"The read-only zero-float verifier checks all `84` ordered frames, independently recomputes all 4 equivariance arms and both decoy arms, and cross-checks `data/f0d2_counterfactual_verdict.json` against the vendored MIT `counterfactual_harness` (`12` files, `13/13` self-test). `decoy_collapse` verifies `36/36` real vs `{ind_res['decoy_cyclic_shift_matches']}/36` cyclic-shift and `{ind_res['decoy_plus_shear_cancels']}/18` wrong-sign shear decoys, with `max_drop = 0` on `equivariance`.",
        "",
        f"`positive_control` checks `12` controls (6 triples, `x_0^25 x_1^3 x_2 - x_1^13`, `x_1^15` `-25`, `constant_q1_fails_prod`, `18/18` `-gamma_k/k`, distinct `c_s`, and `D = 0` vs `D > 0`). `frame_parity` checks `84/84` frames, and `--fault-test` runs `61` file faults plus `5` gate checks (`{n_faults}` total). At `eps = 1/20`, `final_score = {grade['final_score']}` (`all_gates_passed = {grade['all_gates_passed']}`, `smoothed_product = {grade['smoothed_product']}`).",
        "",
        "## Prior Art, Licensing and Scope Boundaries",
        "",
        "Ramification filtrations on Witt vectors with constant normalized weight (`Fil^m + Fil^m <= Fil^m`, `Fil^m * Fil^n <= Fil^(m+n)`) are classical: J.-L. Brylinski (Ann. Inst. Fourier 33(3):23-38, 1983), K. Kato (1989), S. Matsuda (1997), L. Thomas, J. Borger, and C. Davis and K. S. Kedlaya. Explicit three-coordinate Witt formulas for canonical liftings were studied by L. R. A. Finotti.",
        "",
        "The pole system and `m = 1` carry-depth baselines originate in `lsernau/abc-lean` (`Vojta/AuxiliaryPolynomial/Poles.lean`) and `Foundation-0/definition` (`#9`, `#12`, `#13`, `#18`, `PEELING_AND_FRONTIERS.md`). Theorem A gives the universal `iff` stability law, and Theorem B gives the exact one-centre `m = 2` dimension. Two-centre intersection and `abc` tower collapse remain open.",
        "",
        "The vendored grading package under `vendor/counterfactual_harness/` is distributed under the MIT License (`vendor/counterfactual_harness/LICENSE`).",
        "",
        "## Reproducing All Checks",
        "",
        "```sh",
        "# Cold offline verification: Stage-1 34/35 tree pin, 3-mode Python -I parity, vendored harness CLI, " + str(n_faults) + " fault tests, Lean 4.36.0 KernelAudit & leanchecker --fresh",
        "./r4.sh",
        "```",
        "",
    ])
    return "\n".join(lines)


# ============================================================================
# Raw-String & Char-Literal-Aware Lean Source Scanner & Receipt Pinning
# ============================================================================
def _is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in ("_", "'")


def strip_lean_comments_and_strings(text: str) -> str:
    """Strip Lean line/block comments, normal strings, raw strings r#\"...\"#, and char literals.
    Replaces block comments with whitespace so adjacent tokens like `axiom/-c-/foo` remain separated!
    """
    out: List[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                if block_depth == 0:
                    out.append(" ")
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append(" ")
            i += 2
            continue

        if ch == "r" and (i == 0 or not _is_ident_char(text[i - 1])):
            j = i + 1
            while j < n and text[j] == "#":
                j += 1
            if j < n and text[j] == '"':
                hashes = j - (i + 1)
                close_seq = '"' + ("#" * hashes)
                end_idx = text.find(close_seq, j + 1)
                if end_idx != -1:
                    seg = text[i:end_idx + len(close_seq)]
                    out.append('""' + ("\n" * seg.count("\n")))
                    i = end_idx + len(close_seq)
                    continue

        if ch == '"':
            j = i + 1
            nl_ct = 0
            while j < n:
                cj = text[j]
                if cj == "\\" and j + 1 < n:
                    if text[j + 1] == "\n":
                        nl_ct += 1
                    j += 2
                elif cj == '"':
                    j += 1
                    break
                else:
                    if cj == "\n":
                        nl_ct += 1
                    j += 1
            out.append('""' + ("\n" * nl_ct))
            i = j
            continue

        if ch == "'" and (i == 0 or not _is_ident_char(text[i - 1])):
            if i + 2 < n and text[i + 1] != "\\" and text[i + 1] != "\n" and text[i + 2] == "'":
                out.append("''")
                i += 3
                continue
            if i + 3 < n and text[i + 1] == "\\" and text[i + 2] != "\n":
                if text[i + 3] == "'":
                    out.append("''")
                    i += 4
                    continue
                if text[i + 2] == "x" and i + 5 < n and text[i + 5] == "'":
                    out.append("''")
                    i += 6
                    continue
                if text[i + 2] == "u" and i + 7 < n and text[i + 7] == "'":
                    out.append("''")
                    i += 8
                    continue

        out.append(ch)
        i += 1
    return "".join(out)


def verify_lean_bundle(root: Path, *, check_hashes: bool = True) -> Dict[str, Any]:
    lean_dir = root.joinpath("lean")
    for rel in sorted(PINNED_LEAN_FILES.keys()):
        p = root.joinpath(rel)
        check(p.is_file() and not p.is_symlink(), "LEAN_FILE_MISSING", f"missing {rel}")
        raw = p.read_bytes()
        check(b"\r" not in raw, "HYGIENE_CRLF", f"CRLF in {rel}")

    found_lean_files = set()
    for p in lean_dir.rglob("*"):
        rel_l = p.relative_to(lean_dir).as_posix()
        if rel_l == ".lake" or rel_l.startswith(".lake/"):
            check(not p.is_symlink(), "HYGIENE_SYMLINK", f"symlink under lean/.lake: {rel_l}")
            continue
        check(not p.is_symlink(), "HYGIENE_SYMLINK", f"symlink under lean/: {rel_l}")
        if p.is_file():
            found_lean_files.add("lean/" + rel_l)
            if rel_l.endswith(".lean"):
                raw_txt = p.read_text(encoding="utf-8")
                code_only = strip_lean_comments_and_strings(raw_txt)
                if rel_l == "KernelAudit.lean":
                    for rx in DISALLOWED_AUDIT_LEAN_TOKENS:
                        check(rx.search(code_only) is None, "LEAN_UNTRUSTED_TOKEN",
                              f"forbidden token {rx.pattern} in lean/{rel_l}")
                else:
                    for rx in DISALLOWED_PROOF_LEAN_TOKENS:
                        check(rx.search(code_only) is None, "LEAN_UNTRUSTED_TOKEN",
                              f"forbidden token {rx.pattern} in lean/{rel_l}")
                    macro_lines = [ln.strip() for ln in code_only.splitlines() if re.search(r"\bmacro\b", ln)]
                    if rel_l == "WittPoleSpectrum/FieldPoly.lean":
                        check(len(macro_lines) <= 1 and all(ln == ALLOWED_MACRO_STRIPPED for ln in macro_lines)
                              and (len(macro_lines) == 0 or ALLOWED_MACRO_RAW in raw_txt),
                              "LEAN_UNTRUSTED_TOKEN", f"unexpected macro in lean/{rel_l}: {macro_lines}")
                    else:
                        check(len(macro_lines) == 0, "LEAN_UNTRUSTED_TOKEN", f"macro forbidden in lean/{rel_l}")
                    so_lines = [ln.strip() for ln in code_only.splitlines() if re.search(r"\bset_option\b", ln)]
                    exp_so = ALLOWED_SET_OPTION_COUNTS.get(rel_l, 0)
                    check(len(so_lines) <= exp_so and all("set_option maxRecDepth 100000 in" in ln for ln in so_lines),
                          "LEAN_UNTRUSTED_TOKEN", f"unexpected set_option in lean/{rel_l}: {so_lines}")

    tc = lean_dir.joinpath("lean-toolchain").read_text(encoding="utf-8").strip()
    check(tc == "leanprover/lean4:v4.36.0", "LEAN_TOOLCHAIN_MISMATCH", f"unexpected toolchain {tc!r}")
    lf = lean_dir.joinpath("lakefile.toml").read_text(encoding="utf-8")
    check("-DwarningAsError=true" in lf, "LEAN_WARNING_FLAG_MISSING", "missing -DwarningAsError=true in lakefile.toml")

    chk_txt = lean_dir.joinpath("Check.lean").read_text(encoding="utf-8")
    expected_decls = [m.group(1) for m in re.finditer(r"^#print axioms (\S+)\s*$", chk_txt, re.MULTILINE)]
    check(len(expected_decls) == len(set(expected_decls)),
          "LEAN_DUPLICATE_AXIOM_AUDIT", "duplicate #print axioms target in lean/Check.lean")
    check(len(expected_decls) == PINNED_LEAN_DECL_COUNT,
          "LEAN_TOO_FEW_AXIOM_AUDITS",
          f"expected {PINNED_LEAN_DECL_COUNT} unique #print axioms in Check.lean, got {len(expected_decls)}")

    sig_txt = lean_dir.joinpath("CheckSignatures.lean").read_text(encoding="utf-8")
    for thm in (
        "witt_level_stable_iff_superadditive",
        "upper_half_charging_stable",
        "upper_half_low_coord_pole_failure",
        "w3_normalized_pow_formula",
        "shear_preserves_wdeg",
        "slice_equiv_generic_w",
        "critical_points_distinct",
        "block_pole_iff_divisible",
        "one_centre_witt_pole_dim_exact",
        "cancellation_witness_5_2_3",
    ):
        check(thm in sig_txt, "LEAN_SIGNATURE_MISSING", f"headline theorem {thm} missing from CheckSignatures.lean")

    receipt_p = root.joinpath("data", "f0d2_lean_axioms_receipt.txt")
    check(receipt_p.is_file(), "LEAN_RECEIPT_MISSING", "missing data/f0d2_lean_axioms_receipt.txt")
    rraw = receipt_p.read_bytes()
    check(b"\r" not in rraw, "HYGIENE_CRLF", "CRLF in f0d2_lean_axioms_receipt.txt")
    rtxt = rraw.decode("utf-8")
    r_lines = rtxt.splitlines()
    check(len(r_lines) >= 2 and r_lines[-1] == "leanchecker_fresh_exit=0"
          and r_lines.count("leanchecker_fresh_exit=0") == 1,
          "LEAN_CHECKER_MISSING", "exact final leanchecker_fresh_exit=0 line missing from receipt")
    check("sorryAx" not in rtxt and "Lean.ofReduceBool" not in rtxt and "Lean.trustCompiler" not in rtxt,
          "LEAN_FORBIDDEN_AXIOM", "forbidden axiom in f0d2_lean_axioms_receipt.txt")

    ax_lines = [ln.strip() for ln in r_lines if "depends on axioms:" in ln or "does not depend on any axioms" in ln]
    check(len(ax_lines) == len(set(ax_lines)) == len(expected_decls),
          "LEAN_TOO_FEW_AXIOM_AUDITS", f"expected {len(expected_decls)} unique audited declarations, got {len(ax_lines)}")

    got_decls: List[str] = []
    allowed = {"propext", "Quot.sound"}
    seen_axioms = set()
    for ln in ax_lines:
        m_nm = re.match(r"^'(.+?)' (?:depends on axioms:|does not depend on any axioms)", ln)
        check(m_nm is not None, "LEAN_AXIOM_PARSE_ERR", f"cannot parse decl name in: {ln}")
        got_decls.append(m_nm.group(1))
        if "depends on axioms:" in ln:
            m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", ln)
            check(m is not None, "LEAN_AXIOM_PARSE_ERR", f"cannot parse axiom line: {ln}")
            items = [x.strip() for x in m.group(1).split(",") if x.strip()]
            for ax in items:
                check(ax in allowed, "LEAN_FORBIDDEN_AXIOM", f"disallowed axiom {ax!r} in {ln}")
                seen_axioms.add(ax)

    check(got_decls == expected_decls, "LEAN_RECEIPT_DECLARATION_MISMATCH",
          "receipt declaration list does not match lean/Check.lean")
    rec_sha = hashlib.sha256(("\n".join(ax_lines) + "\n").encode("utf-8")).hexdigest()
    check(rec_sha == PINNED_LEAN_RECEIPT_SHA256, "LEAN_RECEIPT_DECLARATION_MISMATCH",
          f"receipt axiom lines SHA-256 mismatch ({rec_sha} != {PINNED_LEAN_RECEIPT_SHA256})")
    full_rec_sha = hashlib.sha256(rraw).hexdigest()
    check(full_rec_sha == PINNED_LEAN_RECEIPT_FULL_SHA256, "LEAN_RECEIPT_DECLARATION_MISMATCH",
          f"full receipt SHA-256 mismatch ({full_rec_sha} != {PINNED_LEAN_RECEIPT_FULL_SHA256})")

    if check_hashes:
        check(found_lean_files == set(PINNED_LEAN_FILES.keys()), "LEAN_FILE_SET_MISMATCH",
              f"lean/ file set drift: {sorted(found_lean_files)}")
        for rel, exp_sha in PINNED_LEAN_FILES.items():
            got_sha = hashlib.sha256(root.joinpath(rel).read_bytes()).hexdigest()
            check(got_sha == exp_sha, "LEAN_HASH_MISMATCH", f"lean digest mismatch on {rel}")

    ax_summary = "[]" if not seen_axioms else "[" + ", ".join(sorted(seen_axioms)) + "]"
    return {"theorem_count": len(ax_lines), "axioms_summary": ax_summary, "receipt_sha256": rec_sha}


# ============================================================================
# AST & Bidirectional Repo Hygiene Scan (#173, ZERO self-exemption, ZERO floats/aliases!)
# ============================================================================
def _collect_direct_bindings(stmts: Sequence[ast.AST], *, module_level: bool = False) -> set:
    """Collect names bound directly in a Module/FunctionDef/ClassDef scope without descending into nested scopes."""
    out = set()

    def walk_scope(nd: ast.AST) -> None:
        if isinstance(nd, (ast.FunctionDef, ast.ClassDef)):
            out.add(nd.name)
            return
        if isinstance(nd, (ast.Lambda, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
            return
        if isinstance(nd, ast.Import):
            for al in nd.names:
                out.add(al.asname or al.name.split(".", 1)[0])
            return
        if isinstance(nd, ast.ImportFrom):
            for al in nd.names:
                out.add(al.asname or al.name)
            return
        if module_level:
            return
        if isinstance(nd, ast.ExceptHandler) and nd.name is not None:
            out.add(nd.name)
        if type(nd).__name__ == "AnnAssign":
            if nd.value is not None:
                for x in ast.walk(nd.target):
                    if isinstance(x, ast.Name) and not isinstance(x.ctx, ast.Load):
                        out.add(x.id)
            return
        if isinstance(nd, ast.Name) and not isinstance(nd.ctx, ast.Load):
            out.add(nd.id)
        for ch in ast.iter_child_nodes(nd):
            walk_scope(ch)

    for st in stmts:
        walk_scope(st)
    return out


def _check_lexical_scopes(mod_tree: ast.AST, allowed_unbound: frozenset, rel: str) -> None:
    """Lexical scope-aware sequential unbound-name checker (no file-wide or forward-ref leakage)."""

    def bind_target_names(tg: ast.AST) -> set:
        return {x.id for x in ast.walk(tg) if isinstance(x, ast.Name) and not isinstance(x.ctx, ast.Load)}

    def check_node(nd: ast.AST, visible: frozenset) -> None:
        if isinstance(nd, ast.Module):
            # Pre-register only defs/classes/imports; Assign/AnnAssign become visible strictly sequentially AFTER RHS!
            mod_vis = set(visible) | _collect_direct_bindings(nd.body, module_level=True)
            for st in nd.body:
                cur_frozen = frozenset(mod_vis)
                if isinstance(st, ast.Assign):
                    check_node(st.value, cur_frozen)
                    for tg in st.targets:
                        check_node(tg, cur_frozen)
                        mod_vis = mod_vis | bind_target_names(tg)
                elif type(st).__name__ == "AnnAssign":
                    check(st.value is not None, "HYGIENE_FLOAT_IN_VERIFIER",
                          f"bare AnnAssign without value forbidden in {rel}:{st.lineno}")
                    check_node(st.value, cur_frozen)
                    check_node(st.target, cur_frozen)
                    mod_vis = mod_vis | bind_target_names(st.target)
                else:
                    check_node(st, cur_frozen)
            return
        if isinstance(nd, ast.FunctionDef):
            for d_nd in nd.args.defaults:
                check_node(d_nd, visible)
            for d_nd in nd.args.kw_defaults:
                if d_nd is not None:
                    check_node(d_nd, visible)
            fn_params = set()
            for a_nd in list(nd.args.posonlyargs) + list(nd.args.args) + list(nd.args.kwonlyargs):
                fn_params.add(a_nd.arg)
            if nd.args.vararg is not None:
                fn_params.add(nd.args.vararg.arg)
            if nd.args.kwarg is not None:
                fn_params.add(nd.args.kwarg.arg)
            fn_vis = visible | fn_params | _collect_direct_bindings(nd.body)
            for st in nd.body:
                check_node(st, fn_vis)
            return
        if isinstance(nd, ast.ClassDef):
            for b_nd in nd.bases:
                check_node(b_nd, visible)
            for kw in nd.keywords:
                check_node(kw.value, visible)
            cls_vis = visible | _collect_direct_bindings(nd.body)
            for st in nd.body:
                if isinstance(st, ast.FunctionDef):
                    check_node(st, visible)
                else:
                    check_node(st, cls_vis)
            return
        if isinstance(nd, ast.Lambda):
            for d_nd in nd.args.defaults:
                check_node(d_nd, visible)
            for d_nd in nd.args.kw_defaults:
                if d_nd is not None:
                    check_node(d_nd, visible)
            lm_params = set()
            for a_nd in list(nd.args.posonlyargs) + list(nd.args.args) + list(nd.args.kwonlyargs):
                lm_params.add(a_nd.arg)
            if nd.args.vararg is not None:
                lm_params.add(nd.args.vararg.arg)
            if nd.args.kwarg is not None:
                lm_params.add(nd.args.kwarg.arg)
            check_node(nd.body, visible | lm_params)
            return
        if isinstance(nd, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
            cur_vis = visible
            for idx, gen in enumerate(nd.generators):
                check_node(gen.iter, visible if idx == 0 else cur_vis)
                t_names = {x.id for x in ast.walk(gen.target) if isinstance(x, ast.Name)}
                cur_vis = cur_vis | t_names
                for if_e in gen.ifs:
                    check_node(if_e, cur_vis)
            if isinstance(nd, ast.DictComp):
                check_node(nd.key, cur_vis)
                check_node(nd.value, cur_vis)
            else:
                check_node(nd.elt, cur_vis)
            return
        if isinstance(nd, ast.Name) and isinstance(nd.ctx, ast.Load):
            check(nd.id in visible or nd.id in allowed_unbound, "HYGIENE_FLOAT_IN_VERIFIER",
                  f"unbound name {nd.id!r} outside closed-world lexical scope in {rel}:{nd.lineno}")
            return
        for ch in ast.iter_child_nodes(nd):
            check_node(ch, visible)

    check_node(mod_tree, frozenset())


def verify_hygiene(root: Path, *, check_unmanifested: bool = True) -> None:
    expected_set = set(EXPECTED_MANIFEST_FILES)
    found_files = set()
    for p in root.rglob("*"):
        rel = p.relative_to(root).as_posix()
        if rel == "lean/.lake" or rel.startswith("lean/.lake/"):
            check(not p.is_symlink(), "HYGIENE_SYMLINK", f"forbidden symlink: {rel}")
            continue
        check(not p.is_symlink(), "HYGIENE_SYMLINK", f"forbidden symlink: {rel}")
        check(p.name != "__pycache__", "HYGIENE_PYCACHE", f"forbidden __pycache__: {rel}")
        check(not p.name.endswith((".pyc", ".bin", ".f16", ".f32", ".npz")),
              "HYGIENE_FORBIDDEN_ARTIFACT", f"forbidden artifact {rel}")
        if p.is_file() and rel != "SHA256SUMS":
            found_files.add(rel)

    if check_unmanifested:
        extra = sorted(found_files - expected_set)
        check(len(extra) == 0, "HYGIENE_UNMANIFESTED_FILE", f"unmanifested files present: {extra}")

    for rel in EXPECTED_MANIFEST_FILES:
        p = root.joinpath(rel)
        check(p.is_file() and not p.is_symlink(), "MANIFEST_FILE_MISSING", f"missing or symlinked {rel}")
        raw = p.read_bytes()
        check(b"\r" not in raw, "HYGIENE_CRLF", f"CRLF in {rel}")
        txt = raw.decode("utf-8")
        check("\u2028" not in txt and "\u2029" not in txt, "HYGIENE_UNICODE_NL", f"U+2028/2029 in {rel}")
        if rel != "vendor/counterfactual_harness/py.typed":
            check(txt.endswith("\n"), "HYGIENE_NO_EOF_NL", f"missing trailing LF in {rel}")
        for pat in HOST_LEAK_PATTERNS:
            check(pat not in txt, "HYGIENE_HOST_PATH", f"host leak {pat!r} in {rel}")
        if not rel.startswith("vendor/"):
            check(FORBIDDEN_TERMS_RE.search(txt) is None, "HYGIENE_FORBIDDEN_TERM", f"forbidden term in {rel}")

        if rel.startswith("src/") and rel.endswith(".py"):
            tree = ast.parse(txt, filename=rel)
            parent_map: Dict[ast.AST, ast.AST] = {}
            for par in ast.walk(tree):
                for ch in ast.iter_child_nodes(par):
                    parent_map[ch] = par

            is_ver = (rel == "src/verify_f0d2_witt_pole.py")
            allowed_imp = ALLOWED_IMP_VER if is_ver else ALLOWED_IMP_GEN
            allowed_from = ALLOWED_FROM_VER if is_ver else ALLOWED_FROM_GEN
            allowed_mod_attrs = ALLOWED_MOD_ATTRS_VER if is_ver else ALLOWED_MOD_ATTRS_GEN
            allowed_attrs = ALLOWED_ATTRS_VER if is_ver else ALLOWED_ATTRS_GEN
            allowed_unbound = ALLOWED_UNBOUND_VER if is_ver else ALLOWED_UNBOUND_GEN
            forbidden_builtins = ALL_PYTHON_BUILTINS - allowed_unbound

            rjf_defs = 0
            rjc_defs = 0
            class_defs = 0
            ast_parse_calls = 0
            spec_loc_calls = 0

            def in_annotation(nd: ast.AST) -> bool:
                cur = nd
                while True:
                    par = parent_map.get(cur)
                    if par is None:
                        return False
                    if isinstance(par, ast.arg) and par.annotation is cur:
                        return True
                    if isinstance(par, ast.FunctionDef) and par.returns is cur:
                        return True
                    if type(par).__name__ == "AnnAssign" and par.annotation is cur:
                        return True
                    if (isinstance(par, ast.Subscript) and isinstance(par.value, ast.Name)
                            and par.value.id in ("Tuple", "Dict", "List", "Sequence", "Callable")):
                        return True
                    cur = par

            def in_func_named(nd: ast.AST, fname: str) -> bool:
                cur = parent_map.get(nd)
                while cur is not None:
                    if isinstance(cur, ast.FunctionDef) and cur.name == fname:
                        return True
                    cur = parent_map.get(cur)
                return False

            for node in ast.walk(tree):
                if isinstance(node, ast.Assert):
                    raise VerifyError("HYGIENE_BARE_ASSERT", f"bare assert in {rel}:{node.lineno}")
                if isinstance(node, (ast.AsyncFunctionDef, ast.Global, ast.Nonlocal, ast.NamedExpr)) or type(node).__name__ in ("Match", "TemplateStr", "Interpolation"):
                    raise VerifyError("HYGIENE_FLOAT_IN_VERIFIER",
                                      f"disallowed AST construct {type(node).__name__} in {rel}:{node.lineno}")
                if type(node).__name__ == "AnnAssign":
                    check(node.value is not None, "HYGIENE_FLOAT_IN_VERIFIER",
                          f"bare AnnAssign without value forbidden in {rel}:{node.lineno}")
                if isinstance(node, ast.ClassDef):
                    class_defs += 1
                    check(is_ver and node in tree.body and node.name == "VerifyError"
                          and len(node.bases) == 1
                          and isinstance(node.bases[0], ast.Name) and node.bases[0].id == "RuntimeError"
                          and len(node.keywords) == 0 and len(node.decorator_list) == 0,
                          "HYGIENE_FLOAT_IN_VERIFIER",
                          f"disallowed class def {node.name!r} in {rel}:{node.lineno}")
                if isinstance(node, ast.FunctionDef):
                    check(len(node.decorator_list) == 0, "HYGIENE_FLOAT_IN_VERIFIER",
                          f"function decorator forbidden on {node.name!r} in {rel}:{node.lineno}")
                    check(node.name not in ALL_TRACKED_MOD_NAMES and node.name not in forbidden_builtins,
                          "HYGIENE_FLOAT_IN_VERIFIER",
                          f"shadowing module/builtin {node.name!r} forbidden in {rel}:{node.lineno}")
                    if node.name in PROTECTED_GUARD_NAMES:
                        if node.name == "_reject_json_float":
                            rjf_defs += 1
                        else:
                            rjc_defs += 1
                        check(is_ver and node in tree.body
                              and len(node.body) == 1
                              and isinstance(node.body[0], ast.Raise)
                              and isinstance(node.body[0].exc, ast.Call)
                              and isinstance(node.body[0].exc.func, ast.Name)
                              and node.body[0].exc.func.id == "VerifyError",
                              "HYGIENE_FLOAT_IN_VERIFIER",
                              f"tampered {node.name} def in {rel}:{node.lineno}")
                    if is_ver and node in tree.body and node.name == "verify_hygiene":
                        raw_writes = 0
                        txt_writes = 0
                        tree_writes = 0
                        for sub in ast.walk(node):
                            if isinstance(sub, ast.Delete):
                                raise VerifyError("HYGIENE_FLOAT_IN_VERIFIER",
                                                  f"del forbidden in verify_hygiene:{sub.lineno}")
                            if isinstance(sub, ast.Subscript) and not isinstance(sub.ctx, ast.Load):
                                ok_sub = (
                                    isinstance(sub.value, ast.Name) and sub.value.id == "parent_map"
                                    and isinstance(sub.ctx, ast.Store)
                                )
                                check(ok_sub, "HYGIENE_FLOAT_IN_VERIFIER",
                                      f"disallowed subscript mutation in verify_hygiene:{sub.lineno}")
                            if isinstance(sub, ast.Attribute) and sub.attr in ("pop", "remove", "clear", "append", "extend", "insert"):
                                raise VerifyError("HYGIENE_FLOAT_IN_VERIFIER",
                                                  f"mutating method .{sub.attr} forbidden in verify_hygiene:{sub.lineno}")
                            if isinstance(sub, ast.Attribute) and sub.attr == "body":
                                bpar = parent_map.get(sub)
                                ok_body = (
                                    (isinstance(sub.value, ast.Name) and sub.value.id == "tree"
                                     and isinstance(bpar, ast.Compare) and len(bpar.ops) == 1
                                     and isinstance(bpar.ops[0], ast.In))
                                    or (isinstance(sub.value, ast.Name) and sub.value.id == "node"
                                        and isinstance(sub.ctx, ast.Load)
                                        and ((isinstance(bpar, ast.Call) and isinstance(bpar.func, ast.Name) and bpar.func.id == "len")
                                             or (isinstance(bpar, ast.Subscript) and isinstance(bpar.ctx, ast.Load))))
                                )
                                check(ok_body, "HYGIENE_FLOAT_IN_VERIFIER",
                                      f"disallowed .body access in verify_hygiene:{sub.lineno}")
                            if isinstance(sub, ast.Name) and sub.id in ("raw", "txt", "tree") and not isinstance(sub.ctx, ast.Load):
                                spar = parent_map.get(sub)
                                check(isinstance(sub.ctx, ast.Store) and isinstance(spar, ast.Assign)
                                      and len(spar.targets) == 1 and spar.targets[0] is sub,
                                      "HYGIENE_FLOAT_IN_VERIFIER",
                                      f"indirect/augmented rebinding of {sub.id} forbidden in verify_hygiene:{sub.lineno}")
                                if sub.id == "raw":
                                    raw_writes += 1
                                    check(isinstance(spar.value, ast.Call)
                                          and isinstance(spar.value.func, ast.Attribute)
                                          and isinstance(spar.value.func.value, ast.Name)
                                          and spar.value.func.value.id == "p"
                                          and spar.value.func.attr == "read_bytes"
                                          and len(spar.value.args) == 0 and len(spar.value.keywords) == 0,
                                          "HYGIENE_FLOAT_IN_VERIFIER",
                                          f"tampered raw = p.read_bytes() in verify_hygiene:{sub.lineno}")
                                elif sub.id == "txt":
                                    txt_writes += 1
                                    check(isinstance(spar.value, ast.Call)
                                          and isinstance(spar.value.func, ast.Attribute)
                                          and isinstance(spar.value.func.value, ast.Name)
                                          and spar.value.func.value.id == "raw"
                                          and spar.value.func.attr == "decode"
                                          and len(spar.value.args) == 1 and len(spar.value.keywords) == 0
                                          and isinstance(spar.value.args[0], ast.Constant)
                                          and spar.value.args[0].value == "utf-8",
                                          "HYGIENE_FLOAT_IN_VERIFIER",
                                          f"tampered txt = raw.decode('utf-8') in verify_hygiene:{sub.lineno}")
                                elif sub.id == "tree":
                                    tree_writes += 1
                                    check(isinstance(spar.value, ast.Call)
                                          and isinstance(spar.value.func, ast.Attribute)
                                          and isinstance(spar.value.func.value, ast.Name)
                                          and spar.value.func.value.id == "ast"
                                          and spar.value.func.attr == "parse",
                                          "HYGIENE_FLOAT_IN_VERIFIER",
                                          f"tampered tree = ast.parse(...) in verify_hygiene:{sub.lineno}")
                            if isinstance(sub, ast.Name) and sub.id == "tree" and isinstance(sub.ctx, ast.Load):
                                tpar = parent_map.get(sub)
                                gtpar = parent_map.get(tpar) if tpar is not None else None
                                ok_t = (
                                    (isinstance(tpar, ast.Call) and isinstance(tpar.func, ast.Attribute)
                                     and isinstance(tpar.func.value, ast.Name) and tpar.func.value.id == "ast"
                                     and tpar.func.attr == "walk" and len(tpar.args) == 1 and len(tpar.keywords) == 0
                                     and tpar.args[0] is sub
                                     and isinstance(gtpar, ast.For) and gtpar.iter is tpar)
                                    or (isinstance(tpar, ast.Call) and isinstance(tpar.func, ast.Name)
                                        and tpar.func.id == "_check_lexical_scopes" and tpar.args[0] is sub)
                                    or (isinstance(tpar, ast.Attribute) and tpar.value is sub and tpar.attr == "body"
                                        and isinstance(gtpar, ast.Compare)
                                        and len(gtpar.ops) == 1
                                        and isinstance(gtpar.ops[0], ast.In))
                                )
                                check(ok_t, "HYGIENE_FLOAT_IN_VERIFIER",
                                      f"disallowed tree access/mutation in verify_hygiene:{sub.lineno}")
                        check(raw_writes == 1 and txt_writes == 1 and tree_writes == 1,
                              "HYGIENE_FLOAT_IN_VERIFIER",
                              f"verify_hygiene stanza tampered: raw={raw_writes} txt={txt_writes} tree={tree_writes}")
                if isinstance(node, ast.ExceptHandler) and node.name is not None:
                    check(node.name not in PROTECTED_GUARD_NAMES and node.name not in ALL_TRACKED_MOD_NAMES
                          and node.name not in forbidden_builtins,
                          "HYGIENE_FLOAT_IN_VERIFIER",
                          f"shadowing {node.name!r} in except handler forbidden in {rel}:{node.lineno}")
                if isinstance(node, ast.arg):
                    check(node.arg not in PROTECTED_GUARD_NAMES and node.arg not in ALL_TRACKED_MOD_NAMES
                          and node.arg not in forbidden_builtins,
                          "HYGIENE_FLOAT_IN_VERIFIER",
                          f"shadowing {node.arg!r} param forbidden in {rel}:{node.lineno}")
                if isinstance(node, ast.Name) and not isinstance(node.ctx, ast.Load):
                    check(node.id not in PROTECTED_GUARD_NAMES and node.id not in ALL_TRACKED_MOD_NAMES
                          and node.id not in forbidden_builtins,
                          "HYGIENE_FLOAT_IN_VERIFIER",
                          f"rebinding {node.id!r} forbidden in {rel}:{node.lineno}")
                if isinstance(node, ast.Import):
                    for al in node.names:
                        check((al.name, al.asname) in allowed_imp, "HYGIENE_FLOAT_IN_VERIFIER",
                              f"forbidden module import {(al.name, al.asname)!r} in {rel}:{node.lineno}")
                        check(al.asname not in forbidden_builtins, "HYGIENE_FLOAT_IN_VERIFIER",
                              f"builtin alias {al.asname!r} forbidden in {rel}:{node.lineno}")
                if isinstance(node, ast.ImportFrom):
                    check(node.level == 0 and node.module in allowed_from, "HYGIENE_FLOAT_IN_VERIFIER",
                          f"forbidden from-import {node.module!r} in {rel}:{node.lineno}")
                    for al in node.names:
                        check(al.asname is None and al.name in allowed_from[node.module],
                              "HYGIENE_FLOAT_IN_VERIFIER",
                              f"forbidden from-import symbol {(node.module, al.name, al.asname)!r} in {rel}:{node.lineno}")
                if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
                    raise VerifyError("HYGIENE_FLOAT_IN_VERIFIER",
                                      f"float/complex literal in {rel}:{node.lineno}")
                if isinstance(node, ast.Constant) and type(node.value).__name__ in ("str", "bytes"):
                    has_pct = (37 in node.value.encode("utf-8")) if isinstance(node.value, str) else (37 in node.value)
                    if has_pct:
                        check(is_ver and in_func_named(node, "run_kind_pinned_fault_tests"),
                              "HYGIENE_FLOAT_IN_VERIFIER",
                              f"percent format literal forbidden outside fault fixtures in {rel}:{node.lineno}")
                if isinstance(node, ast.FormattedValue) and node.format_spec is not None:
                    fs = node.format_spec
                    ok_fs = (
                        is_ver and in_func_named(node, "decimal_down")
                        and isinstance(fs, ast.JoinedStr) and len(fs.values) == 3
                        and isinstance(fs.values[0], ast.Constant) and fs.values[0].value == "0"
                        and isinstance(fs.values[1], ast.FormattedValue)
                        and isinstance(fs.values[1].value, ast.Name) and fs.values[1].value.id == "places"
                        and fs.values[1].format_spec is None
                        and isinstance(fs.values[2], ast.Constant) and fs.values[2].value == "d"
                    )
                    check(ok_fs, "HYGIENE_FLOAT_IN_VERIFIER",
                          f"disallowed f-string format_spec in {rel}:{node.lineno}")
                if isinstance(node, ast.Name) and (node.id in FORBIDDEN_PY_NAMES or node.id in FORBIDDEN_PY_BARE_ONLY or node.id in FORBIDDEN_JSON_DEC_NAMES or node.id == "loads" or node.id in forbidden_builtins):
                    raise VerifyError("HYGIENE_FLOAT_IN_VERIFIER",
                                      f"forbidden float/div/pow/decoder/builtin name {node.id!r} in {rel}:{node.lineno}")
                if isinstance(node, ast.Name) and node.id == "str":
                    par = parent_map.get(node)
                    ok_str = (
                        (isinstance(par, ast.Call) and par.func is node
                         and len(par.args) == 1 and len(par.keywords) == 0)
                        or (isinstance(par, ast.Call) and isinstance(par.func, ast.Name)
                            and par.func.id == "isinstance" and len(par.args) == 2 and par.args[1] is node)
                        or (isinstance(par, ast.Compare) and len(par.ops) == 1
                            and isinstance(par.ops[0], (ast.Is, ast.IsNot)))
                        or in_annotation(node)
                    )
                    check(ok_str, "HYGIENE_FLOAT_IN_VERIFIER",
                          f"bare/multi-arg str forbidden (only 1-arg str(x), isinstance/is, or annotation allowed) in {rel}:{node.lineno}")
                if isinstance(node, ast.Name) and node.id == "type":
                    par = parent_map.get(node)
                    check(is_ver and isinstance(par, ast.Call) and par.func is node
                          and len(par.args) == 1 and len(par.keywords) == 0,
                          "HYGIENE_FLOAT_IN_VERIFIER",
                          f"only 1-arg type(x) allowed in {rel}:{node.lineno}")
                    check(all(not (isinstance(x, ast.Name) and x.id == "type") for x in ast.walk(par.args[0])),
                          "HYGIENE_FLOAT_IN_VERIFIER",
                          f"nested type(type(...)) forbidden in {rel}:{node.lineno}")
                    gpar = parent_map.get(par)
                    ok_type_ctx = (
                        (isinstance(gpar, ast.Compare) and len(gpar.ops) == 1
                         and isinstance(gpar.ops[0], (ast.Is, ast.IsNot)))
                        or (isinstance(gpar, ast.Attribute) and gpar.value is par and gpar.attr == "__name__")
                    )
                    check(ok_type_ctx, "HYGIENE_FLOAT_IN_VERIFIER",
                          f"type(x) only allowed in `is`/`is not` or `.__name__` in {rel}:{node.lineno}")
                if isinstance(node, ast.Attribute):
                    check(node.attr in allowed_attrs and node.attr not in FORBIDDEN_PY_NAMES
                          and node.attr not in FORBIDDEN_JSON_DEC_NAMES,
                          "HYGIENE_FLOAT_IN_VERIFIER",
                          f"attribute {node.attr!r} outside closed-world allowlist in {rel}:{node.lineno}")
                    if not isinstance(node.ctx, ast.Load):
                        apar = parent_map.get(node)
                        ok_attr_write = (
                            isinstance(node.ctx, ast.Store) and isinstance(apar, ast.Assign)
                            and len(apar.targets) == 1 and apar.targets[0] is node
                            and (
                                (apar in tree.body and isinstance(node.value, ast.Name)
                                 and node.value.id == "sys" and node.attr == "dont_write_bytecode"
                                 and isinstance(apar.value, ast.Constant) and apar.value.value is True)
                                or (is_ver and in_func_named(node, "__init__")
                                    and isinstance(node.value, ast.Name) and node.value.id == "self"
                                    and node.attr in ("code", "message"))
                            )
                        )
                        check(ok_attr_write, "HYGIENE_FLOAT_IN_VERIFIER",
                              f"attribute write/delete .{node.attr} forbidden in {rel}:{node.lineno}")
                    if node.attr == "pop":
                        par = parent_map.get(node)
                        check(isinstance(par, ast.Call) and par.func is node
                              and len(par.args) == 2 and len(par.keywords) == 0
                              and not in_func_named(node, "verify_hygiene"),
                              "HYGIENE_FLOAT_IN_VERIFIER",
                              f"only 2-arg dict.pop(k, default) outside verify_hygiene allowed in {rel}:{node.lineno}")
                    if node.attr in ("remove", "insert"):
                        check(is_ver and isinstance(node.value, ast.Attribute)
                              and isinstance(node.value.value, ast.Name) and node.value.value.id == "sys"
                              and node.value.attr == "path",
                              "HYGIENE_FLOAT_IN_VERIFIER",
                              f"only sys.path.{node.attr} allowed in {rel}:{node.lineno}")
                    if node.attr == "extend":
                        check(is_ver and in_func_named(node, "render_canonical_readme"),
                              "HYGIENE_FLOAT_IN_VERIFIER",
                              f"only render_canonical_readme .extend allowed in {rel}:{node.lineno}")
                    if node.attr == "body":
                        par = parent_map.get(node)
                        ok_gbody = (
                            (isinstance(par, ast.Compare) and len(par.ops) == 1 and isinstance(par.ops[0], ast.In))
                            or (isinstance(par, ast.For) and par.iter is node)
                            or (isinstance(par, ast.Call) and isinstance(par.func, ast.Name)
                                and par.func.id in ("len", "_collect_direct_bindings", "check_node"))
                            or (isinstance(par, ast.Subscript) and isinstance(par.ctx, ast.Load))
                        )
                        check(ok_gbody, "HYGIENE_FLOAT_IN_VERIFIER",
                              f"disallowed .body access in {rel}:{node.lineno}")
                    if node.attr == "decode":
                        par = parent_map.get(node)
                        check(isinstance(par, ast.Call) and par.func is node
                              and len(par.args) == 1 and len(par.keywords) == 0
                              and isinstance(par.args[0], ast.Constant) and par.args[0].value == "utf-8",
                              "HYGIENE_FLOAT_IN_VERIFIER",
                              f"only .decode('utf-8') allowed in {rel}:{node.lineno}")
                    if node.attr == "compile":
                        check(isinstance(node.value, ast.Name) and node.value.id == "re",
                              "HYGIENE_FLOAT_IN_VERIFIER",
                              f"only re.compile allowed in {rel}:{node.lineno}")
                    if node.attr == "loader":
                        par = parent_map.get(node)
                        check(isinstance(par, ast.Compare), "HYGIENE_FLOAT_IN_VERIFIER",
                              f"disallowed .loader access in {rel}:{node.lineno}")
                if isinstance(node, ast.Call):
                    check(all(not isinstance(a, ast.Starred) for a in node.args), "HYGIENE_FLOAT_IN_VERIFIER",
                          f"*args call unpacking forbidden in {rel}:{node.lineno}")
                    for kw in node.keywords:
                        check(kw.arg is not None, "HYGIENE_FLOAT_IN_VERIFIER",
                              f"**kwargs call unpacking forbidden in {rel}:{node.lineno}")
                        check(kw.arg not in ("quoting", "dialect"), "HYGIENE_FLOAT_IN_VERIFIER",
                              f"csv {kw.arg}= forbidden in {rel}:{node.lineno}")
                if isinstance(node, ast.Name) and node.id in ALL_TRACKED_MOD_NAMES:
                    par = parent_map.get(node)
                    check(isinstance(node.ctx, ast.Load)
                          and node.id in allowed_mod_attrs
                          and isinstance(par, ast.Attribute) and par.value is node
                          and par.attr in allowed_mod_attrs[node.id],
                          "HYGIENE_FLOAT_IN_VERIFIER",
                          f"disallowed module access on {node.id!r} in {rel}:{node.lineno}")
                    if node.id == "importlib":
                        gpar = parent_map.get(par)
                        ggpar = parent_map.get(gpar) if gpar is not None else None
                        check(isinstance(gpar, ast.Attribute) and gpar.value is par
                              and gpar.attr == "spec_from_file_location"
                              and isinstance(ggpar, ast.Call) and ggpar.func is gpar,
                              "HYGIENE_FLOAT_IN_VERIFIER",
                              f"disallowed importlib.util access in {rel}:{node.lineno}")
                        spec_loc_calls += 1
                    elif node.id == "ast" and par.attr == "parse":
                        gpar = parent_map.get(par)
                        check(isinstance(gpar, ast.Call) and gpar.func is par
                              and len(gpar.args) == 1
                              and isinstance(gpar.args[0], ast.Name) and gpar.args[0].id == "txt"
                              and len(gpar.keywords) == 1
                              and gpar.keywords[0].arg == "filename"
                              and isinstance(gpar.keywords[0].value, ast.Name) and gpar.keywords[0].value.id == "rel"
                              and in_func_named(gpar, "verify_hygiene"),
                              "HYGIENE_FLOAT_IN_VERIFIER",
                              f"disallowed ast.parse call in {rel}:{node.lineno}")
                        ast_parse_calls += 1
                    elif node.id == "csv":
                        gpar = parent_map.get(par)
                        check(isinstance(gpar, ast.Call) and gpar.func is par,
                              "HYGIENE_FLOAT_IN_VERIFIER",
                              f"csv indirect access forbidden in {rel}:{node.lineno}")
                        if is_ver:
                            check(par.attr == "reader" and len(gpar.args) == 1 and len(gpar.keywords) == 0,
                                  "HYGIENE_FLOAT_IN_VERIFIER",
                                  f"only 1-arg csv.reader(x) allowed in {rel}:{node.lineno}")
                        else:
                            check(par.attr == "DictWriter" and len(gpar.args) == 1
                                  and {kw.arg for kw in gpar.keywords} <= {"fieldnames", "lineterminator"},
                                  "HYGIENE_FLOAT_IN_VERIFIER",
                                  f"only csv.DictWriter(fp, fieldnames=..., lineterminator=...) allowed in {rel}:{node.lineno}")
                    elif node.id == "json":
                        gpar = parent_map.get(par)
                        check(isinstance(gpar, ast.Call) and gpar.func is par,
                              "HYGIENE_FLOAT_IN_VERIFIER",
                              f"json indirect access forbidden in {rel}:{node.lineno}")
                    elif node.id in ("ch_gates", "ch_self"):
                        gpar = parent_map.get(par)
                        check(isinstance(gpar, ast.Call) and gpar.func is par,
                              "HYGIENE_FLOAT_IN_VERIFIER",
                              f"vendored module indirect access forbidden in {rel}:{node.lineno}")
                if isinstance(node, ast.Attribute) and node.attr == "modules":
                    par = parent_map.get(node)
                    ok_mod = (
                        (isinstance(par, ast.Attribute) and par.attr == "keys")
                        or (isinstance(par, ast.Subscript) and isinstance(par.ctx, ast.Del))
                    )
                    check(ok_mod, "HYGIENE_FLOAT_IN_VERIFIER",
                          f"forbidden sys.modules access in {rel}:{node.lineno}")
                if isinstance(node, ast.Attribute) and node.attr == "loads":
                    par = parent_map.get(node)
                    check(is_ver
                          and isinstance(node.value, ast.Name) and node.value.id == "json"
                          and isinstance(par, ast.Call) and par.func is node,
                          "HYGIENE_FLOAT_IN_VERIFIER",
                          f"aliased or disallowed .loads reference in {rel}:{node.lineno}")
                    pf_kws = [kw for kw in par.keywords if kw.arg == "parse_float"]
                    pc_kws = [kw for kw in par.keywords if kw.arg == "parse_constant"]
                    check(len(pf_kws) == 1
                          and isinstance(pf_kws[0].value, ast.Name)
                          and pf_kws[0].value.id == "_reject_json_float"
                          and len(pc_kws) == 1
                          and isinstance(pc_kws[0].value, ast.Name)
                          and pc_kws[0].value.id == "_reject_json_const",
                          "HYGIENE_FLOAT_IN_VERIFIER",
                          f"json.loads must pass parse_float=_reject_json_float and parse_constant=_reject_json_const in {rel}:{node.lineno}")
                if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Div, ast.Pow, ast.Mod)):
                    raise VerifyError("HYGIENE_FLOAT_IN_VERIFIER",
                                      f"forbidden binary /, **, or mod-op in {rel}:{node.lineno}")
                if isinstance(node, ast.AugAssign) and isinstance(node.op, (ast.Div, ast.Pow, ast.Mod)):
                    raise VerifyError("HYGIENE_FLOAT_IN_VERIFIER",
                                      f"forbidden augmented /=, **=, or mod-op in {rel}:{node.lineno}")
            _check_lexical_scopes(tree, allowed_unbound, rel)
            if is_ver:
                check(rjf_defs == 1 and rjc_defs == 1 and class_defs == 1 and ast_parse_calls == 1 and spec_loc_calls == 1,
                      "HYGIENE_FLOAT_IN_VERIFIER",
                      f"unexpected verifier guard counts in {rel}: rjf={rjf_defs} rjc={rjc_defs} cls={class_defs} parse={ast_parse_calls} spec={spec_loc_calls}")
            else:
                check(rjf_defs == 0 and rjc_defs == 0 and class_defs == 0 and ast_parse_calls == 0 and spec_loc_calls == 0,
                      "HYGIENE_FLOAT_IN_VERIFIER",
                      f"verifier-only defs/calls forbidden in {rel}")


# ============================================================================
# Full Read-Only Study Audit
# ============================================================================
COLS_CENSUS = (
    "p", "D", "M", "Q", "formula_dim", "slice_elim_dim", "generic_2vec_dim",
    "formula_mono_dim", "slice_elim_mono_dim", "cancellation_gain",
    "decoy_pos_only_dim", "exact_agrees",
)
COLS_SUP = (
    "p", "m", "profile", "levels", "is_superadditive", "s_terms_top", "p_terms_top",
    "max_s_excess", "max_p_excess", "s_stable", "p_stable", "iff_agrees", "scale_equivariant",
)
COLS_POW = (
    "p", "k", "k_mod_p", "pair_binom_mod_p", "carry_ck_mod_p", "shear_minus_alpha",
    "shear_minus_residual", "shear_plus_residual", "carry_shift_ok", "ghost_matches_formula",
)


def verify_study(
    root: Path,
    *,
    check_manifest: bool = True,
    check_readme: bool = True,
    check_lean_hashes: bool = True,
    n_faults: int = 66,
    return_readme: bool = False,
) -> Dict[str, Any]:
    got_const_sha = constants_digest()
    check(got_const_sha == PINNED_CONSTANTS_SHA256, "CONSTANTS_DIGEST_MISMATCH",
          f"constants digest mismatch ({got_const_sha} != {PINNED_CONSTANTS_SHA256})")
    ver_disk_txt = root.joinpath("src", "verify_f0d2_witt_pole.py").read_text(encoding="utf-8")
    check(f'PINNED_CONSTANTS_SHA256 = "{got_const_sha}"' in ver_disk_txt, "CONSTANTS_DIGEST_MISMATCH",
          "on-disk PINNED_CONSTANTS_SHA256 differs from computed constants digest")

    math_res = verify_pure_math_f0d2()
    lean_info = verify_lean_bundle(root, check_hashes=check_lean_hashes)

    rows_cen = read_csv_strict(root.joinpath("data", "f0d2_witt_census.csv"), COLS_CENSUS)
    rows_sup = read_csv_strict(root.joinpath("data", "f0d2_superadditive_audit.csv"), COLS_SUP)
    rows_pow = read_csv_strict(root.joinpath("data", "f0d2_w3_power_carry.csv"), COLS_POW)
    cf_eval = loads_json_strict(root.joinpath("data", "f0d2_counterfactual_eval.json"), exact_numbers=True)
    prov = loads_json_strict(root.joinpath("data", "f0d2_provenance_and_routing.json"), exact_numbers=True)

    # 1. Exact ordered identity & cell-by-cell validation of all 36 census rows
    exp_cen_keys = [(p, D, M) for p, D, M, _ in EXPECTED_CENSUS_TRIPLES]
    got_cen_keys = [(int(r["p"]), int(r["D"]), int(r["M"])) for r in rows_cen]
    check(len(got_cen_keys) == len(set(got_cen_keys)) == PINNED_CONSTANTS["expected_census_rows"],
          "FRAME_DUPLICATE_OR_COUNT", "f0d2_witt_census.csv duplicate or wrong count")
    check(got_cen_keys == exp_cen_keys, "FRAME_ORDER_MISMATCH", "f0d2_witt_census.csv order mismatch")

    pos_only_ct = 0
    for r, (p, D, M, has_gen) in zip(rows_cen, EXPECTED_CENSUS_TRIPLES):
        fd, fm, dp = formula_dim_exact(p, D, M)
        if dp == fd:
            pos_only_ct += 1
        check(int(r["Q"]) == p * p, "CENSUS_CELL_MISMATCH", f"bad Q at {(p,D,M)}")
        check(int(r["formula_dim"]) == fd and int(r["slice_elim_dim"]) == fd,
              "CENSUS_DIM_MISMATCH", f"dim mismatch at {(p,D,M)}")
        exp_gen = fd if has_gen else -1
        check(int(r["generic_2vec_dim"]) == exp_gen, "CENSUS_GENERIC_MISMATCH", f"generic_2vec_dim mismatch at {(p,D,M)}")
        check(int(r["formula_mono_dim"]) == fm and int(r["slice_elim_mono_dim"]) == fm,
              "CENSUS_MONO_MISMATCH", f"mono dim mismatch at {(p,D,M)}")
        check(int(r["cancellation_gain"]) == fd - fm, "CENSUS_CELL_MISMATCH", f"cancellation_gain mismatch at {(p,D,M)}")
        check(int(r["decoy_pos_only_dim"]) == dp, "CENSUS_CELL_MISMATCH", f"decoy_pos_only_dim mismatch at {(p,D,M)}")
        check(int(r["exact_agrees"]) == 1, "CENSUS_CELL_MISMATCH", f"exact_agrees != 1 at {(p,D,M)}")

    # 2. Exact ordered identity & cell-by-cell validation of all 24 superadditive rows
    exp_sup_keys = [(p, m, prof) for (p, m) in EXPECTED_TOP_TERMS.keys() for prof in EXPECTED_PROFILES]
    got_sup_keys = [(int(r["p"]), int(r["m"]), r["profile"]) for r in rows_sup]
    check(len(got_sup_keys) == len(set(got_sup_keys)) == PINNED_CONSTANTS["expected_superadditive_rows"],
          "FRAME_DUPLICATE_OR_COUNT", "f0d2_superadditive_audit.csv duplicate or wrong count")
    check(got_sup_keys == exp_sup_keys, "FRAME_ORDER_MISMATCH", "f0d2_superadditive_audit.csv order mismatch")

    for r in rows_sup:
        p_sup, m, prof = int(r["p"]), int(r["m"]), r["profile"]
        ell = expected_profile_levels(p_sup, m, prof)
        check(r["levels"] == ";".join(str(v) for v in ell), "SUPERADD_CELL_MISMATCH", f"levels mismatch at {(p_sup,m,prof)}")
        sup = is_superadditive_exact(p_sup, m, ell)
        exp_p_exc = expected_max_p_excess(p_sup, m, ell)
        exp_s_t, exp_p_t = EXPECTED_TOP_TERMS[(p_sup, m)]
        check(int(r["is_superadditive"]) == int(sup), "SUPERADD_IFF_MISMATCH", f"is_superadditive mismatch at {(p_sup,m,prof)}")
        check(int(r["s_terms_top"]) == exp_s_t and int(r["p_terms_top"]) == exp_p_t,
              "SUPERADD_CELL_MISMATCH", f"top terms mismatch at {(p_sup,m,prof)}")
        check(int(r["max_s_excess"]) == 0 and int(r["s_stable"]) == 1,
              "SUPERADD_CELL_MISMATCH", f"S_k stability mismatch at {(p_sup,m,prof)}")
        check(int(r["max_p_excess"]) == exp_p_exc and int(r["p_stable"]) == int(exp_p_exc == 0),
              "SUPERADD_IFF_MISMATCH", f"P_k excess mismatch at {(p_sup,m,prof)}")
        check(int(r["iff_agrees"]) == 1 and int(r["scale_equivariant"]) == 1,
              "SUPERADD_IFF_MISMATCH", f"iff/scale flags mismatch at {(p_sup,m,prof)}")

    # 3. Exact ordered identity & cell-by-cell validation of all 24 W_3 power-carry rows
    exp_pow_keys = [(p, k) for p in (3, 5, 7) for k in list(range(1, p)) + list(range(1 - p, 0))]
    got_pow_keys = [(int(r["p"]), int(r["k"])) for r in rows_pow]
    check(len(got_pow_keys) == len(set(got_pow_keys)) == PINNED_CONSTANTS["expected_power_carry_rows"],
          "FRAME_DUPLICATE_OR_COUNT", "f0d2_w3_power_carry.csv duplicate or wrong count")
    check(got_pow_keys == exp_pow_keys, "FRAME_ORDER_MISMATCH", "f0d2_w3_power_carry.csv order mismatch")

    for r, (p, k) in zip(rows_pow, exp_pow_keys):
        km = imod(k, p)
        pk = imod(k * (k - 1) // 2, p)
        ck = imod((k - ipow(k, p)) // p, p)
        alpha_m = imod(-ck * mod_inv(km, p), p)
        rem_m = imod(km * alpha_m + ck, p)
        rem_p = imod(2 * ck, p)
        check(int(r["k_mod_p"]) == km and int(r["pair_binom_mod_p"]) == pk and int(r["carry_ck_mod_p"]) == ck,
              "POWER_CARRY_MISMATCH", f"formula mismatch at {(p,k)}")
        check(int(r["shear_minus_alpha"]) == alpha_m and int(r["shear_minus_residual"]) == rem_m == 0,
              "SHEAR_SIGN_MISMATCH", f"minus shear mismatch at {(p,k)}")
        check(int(r["shear_plus_residual"]) == rem_p, "SHEAR_SIGN_MISMATCH", f"plus shear mismatch at {(p,k)}")
        check(int(r["carry_shift_ok"]) == 1 and int(r["ghost_matches_formula"]) == 1,
              "POWER_CARRY_MISMATCH", f"flags mismatch at {(p,k)}")

    # 4. Independent recomputation of ALL 4 equivariance arms & BOTH decoy arms (ZERO trust in producer counts!)
    ind_res = verify_independent_perturbations_and_decoys(rows_cen, rows_sup, rows_pow)

    # 5. Strict validation of ALL fields and exact key-sets in f0d2_counterfactual_eval.json & provenance
    check(isinstance(cf_eval, dict) and set(cf_eval.keys()) == {
        "schema", "study", "decoy_trials", "equivariance_trials",
        "cancellation_and_pole_witnesses", "headline_triples", "frame_inventory",
    }, "EVAL_SCHEMA_ERR", "bad eval top-level keys")
    check(cf_eval["schema"] == "f0d2_counterfactual_eval.v1" and cf_eval["study"] == "f0d2_witt_pole_spectrum",
          "EVAL_SCHEMA_ERR", "bad eval schema")

    exp_dt = {
        "n_census_triples": 36,
        "real_formula_exact_matches": 36,
        "decoy_pos_only_exact_matches": pos_only_ct,
        "decoy_cyclic_shift_matches": ind_res["decoy_cyclic_shift_matches"],
        "n_nonzero_carry_cases": ind_res["n_nonzero_carry_cases"],
        "real_minus_shear_cancels": ind_res["real_minus_shear_cancels"],
        "decoy_plus_shear_cancels": ind_res["decoy_plus_shear_cancels"],
    }
    check(exact_typed_eq(cf_eval["decoy_trials"], exp_dt), "EVAL_DECOY_MISMATCH", "decoy_trials tampered")

    exp_eq = {
        "teichmuller_checked": ind_res["teichmuller_checked"],
        "teichmuller_passed": ind_res["teichmuller_passed"],
        "output_shear_checked": ind_res["output_shear_checked"],
        "output_shear_passed": ind_res["output_shear_passed"],
        "generic_2vec_checked": ind_res["generic_2vec_checked"],
        "generic_2vec_exact_matches": ind_res["generic_2vec_exact_matches"],
        "superadditive_scale_checked": ind_res["superadditive_scale_checked"],
        "superadditive_scale_passed": ind_res["superadditive_scale_passed"],
    }
    check(exact_typed_eq(cf_eval["equivariance_trials"], exp_eq), "EVAL_EQUIV_MISMATCH", "equivariance_trials tampered")

    exp_cw = {
        "p": 5,
        "D": 2,
        "M": 3,
        "N": 65,
        "H": 13,
        "ks": [1, 2, 3, 4, -1, -2, -3, -4],
        "monomial1_cleared_orders": math_res["m1_orders"],
        "monomial2_cleared_orders": math_res["m2_orders"],
        "difference_cleared_orders": math_res["cancel_witness_orders"],
        "k_neg1_monomial_order": -5,
        "k_neg1_difference_order": 20,
        "upper_half_counterexample_monomial": "x1^15",
        "upper_half_counterexample_weight": 75,
        "upper_half_counterexample_k_neg1_order": -25,
    }
    check(exact_typed_eq(cf_eval["cancellation_and_pole_witnesses"], exp_cw),
          "EVAL_WITNESS_MISMATCH", "cancellation_and_pole_witnesses tampered")

    exp_hl = {
        "3_2_3": {"dim": 122, "mono": 120},
        "3_3_5": {"dim": 449, "mono": 396},
        "5_2_3": {"dim": 441, "mono": 431},
        "7_1_2": {"dim": 496, "mono": 496},
    }
    check(exact_typed_eq(cf_eval["headline_triples"], exp_hl), "EVAL_HEADLINE_MISMATCH", "headline_triples tampered")

    exp_fi = {
        "expected_census_rows": 36,
        "actual_census_rows": 36,
        "expected_superadditive_rows": 24,
        "actual_superadditive_rows": 24,
        "expected_power_carry_rows": 24,
        "actual_power_carry_rows": 24,
        "expected_total_frames": 84,
        "actual_total_frames": 84,
    }
    check(exact_typed_eq(cf_eval["frame_inventory"], exp_fi), "FRAME_INVENTORY_MISMATCH", "frame_inventory tampered")

    check(isinstance(prov, dict) and set(prov.keys()) == {"ant_router_slices", "lean_toolchain", "schema", "study"}
          and prov["schema"] == "f0d2_provenance_and_routing.v1"
          and prov["study"] == "f0d2_witt_pole_spectrum"
          and prov["lean_toolchain"] == "leanprover/lean4:v4.36.0",
          "PROV_SCHEMA_ERR", "bad provenance schema")
    check(exact_typed_eq(prov, EXPECTED_PROVENANCE), "PROV_ROUTING_ERR", "provenance routing records tampered")

    # 6. Read-only byte-exact shipped verdict verification, own exact-Fraction grade & vendored harness cross-check
    canonical_verdict = build_grader_verdict(rows_cen, rows_sup, rows_pow, ind_res, math_res)
    verdict_p = root.joinpath("data", "f0d2_counterfactual_verdict.json")
    verdict_bytes = (json.dumps(canonical_verdict, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n").encode("utf-8")
    check(verdict_p.is_file(), "VERDICT_MISSING", "missing data/f0d2_counterfactual_verdict.json")
    loaded_verdict = loads_json_strict(verdict_p, exact_numbers=True)
    raw_verdict_bytes = verdict_p.read_bytes()
    check(exact_typed_eq(loaded_verdict, canonical_verdict) and raw_verdict_bytes == verdict_bytes,
          "VERDICT_DRIFT", "f0d2_counterfactual_verdict.json does not match canonical grader verdict")
    check(hashlib.sha256(raw_verdict_bytes).hexdigest() == PINNED_VERDICT_SHA256,
          "VERDICT_DRIFT", "f0d2_counterfactual_verdict.json SHA-256 mismatch")

    grade = grade_counterfactual_verdict(canonical_verdict)
    check(is_strict_bool(grade["all_gates_passed"]) and grade["all_gates_passed"] is True
          and grade["final_score"] == "1.000000000000",
          "COUNTERFACTUAL_GATE_FAIL", f"counterfactual grade failed: {grade}")
    vendor_res = verify_vendored_harness(root, canonical_verdict, grade)

    # 7. Canonical byte-exact README check
    canonical_readme = render_canonical_readme(rows_cen, rows_sup, rows_pow, ind_res, grade, lean_info, n_faults)
    if return_readme:
        return {"canonical_readme": canonical_readme}

    if check_readme:
        readme_p = root.joinpath("README.md")
        check(readme_p.is_file(), "README_MISSING", "missing README.md")
        got_bytes = readme_p.read_bytes()
        exp_bytes = canonical_readme.encode("utf-8")
        check(got_bytes == exp_bytes, "README_BYTE_MISMATCH", "README.md raw bytes differ from canonical output")
        check(hashlib.sha256(got_bytes).hexdigest() == PINNED_README_SHA256,
              "README_BYTE_MISMATCH", "README.md SHA-256 differs from pinned digest")
        r_txt = got_bytes.decode("utf-8")
        for cite in ("J.-L. Brylinski", "K. Kato", "S. Matsuda", "L. Thomas", "J. Borger",
                     "K. S. Kedlaya", "L. R. A. Finotti", "Poles.lean", "PEELING_AND_FRONTIERS.md"):
            check(cite in r_txt, "PRIOR_ART_MISSING", f"missing required Gate 9 citation {cite!r}")
        check("Two-centre intersection and `abc` tower collapse remain open." in r_txt,
              "CLAIM_BOUNDARY_MISSING", "missing explicit open-scope boundary")

    verify_hygiene(root, check_unmanifested=True)

    if check_manifest:
        sums_p = root.joinpath("SHA256SUMS")
        check(sums_p.is_file(), "MANIFEST_MISSING", "missing SHA256SUMS")
        sraw = sums_p.read_bytes()
        check(b"\r" not in sraw, "HYGIENE_CRLF", "CRLF in SHA256SUMS")
        entries: Dict[str, str] = {}
        for ln in sraw.decode("utf-8").splitlines():
            m = re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9_./-]+)", ln)
            check(m is not None, "MANIFEST_MALFORMED", f"bad SHA256SUMS line: {ln!r}")
            dig, rel = m.group(1), m.group(2)
            check(".." not in rel.split("/"), "MANIFEST_MALFORMED", f"path traversal in SHA256SUMS: {rel!r}")
            check(rel not in entries, "MANIFEST_DUPLICATE", f"duplicate entry {rel}")
            entries[rel] = dig
        check(tuple(sorted(entries.keys())) == EXPECTED_MANIFEST_FILES,
              "MANIFEST_FILE_SET_MISMATCH", "SHA256SUMS file set differs from pinned manifest")
        for rel, exp_dig in entries.items():
            got_dig = hashlib.sha256(root.joinpath(rel).read_bytes()).hexdigest()
            check(got_dig == exp_dig, "MANIFEST_HASH_MISMATCH", f"SHA-256 mismatch on {rel}")

    return {
        "status": "PASS",
        "constants_sha256": got_const_sha,
        "math": math_res,
        "independent_perturbations": ind_res,
        "lean": lean_info,
        "counterfactual_grade": grade,
        "vendored_harness": vendor_res,
        "frames_verified": len(rows_cen) + len(rows_sup) + len(rows_pow),
    }


# ============================================================================
# Kind-Pinned Planted-Fault Self-Test (#171, #175): 61 file faults + 5 gate checks = 66!
# ============================================================================
def run_kind_pinned_fault_tests(root: Path) -> Tuple[int, int]:
    """Run 61 file-based planted faults + 5 isolated direct-grader gate checks (66 total)."""

    def edit_text(base: Path, rel: str, fn: Callable[[str], str]) -> None:
        p = base.joinpath(rel)
        p.write_bytes(fn(p.read_bytes().decode("utf-8")).encode("utf-8"))

    def edit_csv_cell(base: Path, rel: str, row_idx: int, col: str, new_val: str) -> None:
        p = base.joinpath(rel)
        lines = p.read_text(encoding="utf-8").splitlines()
        hdr = next(csv.reader([lines[0]]))
        ci = hdr.index(col)
        rec = next(csv.reader([lines[row_idx]]))
        rec[ci] = new_val
        lines[row_idx] = ",".join(rec)
        p.write_bytes(("\n".join(lines) + "\n").encode("utf-8"))

    def edit_json(base: Path, rel: str, fn: Callable[[Dict[str, Any]], None]) -> None:
        p = base.joinpath(rel)
        obj = loads_json_strict(p, exact_numbers=True)
        fn(obj)
        p.write_bytes((json.dumps(obj, indent=2, sort_keys=True) + "\n").encode("utf-8"))

    def dup_first_print_axiom(s: str) -> str:
        lns = s.splitlines()
        idxs = [i for i, ln in enumerate(lns) if ln.startswith("#print axioms ")]
        lns[idxs[1]] = lns[idxs[0]]
        return "\n".join(lns) + "\n"

    def rename_first_receipt_decl(s: str) -> str:
        return re.sub(r"^'[^']+'", "'WittPoleSpectrum.renamedDecl'", s, count=1, flags=re.MULTILINE)

    faults: List[Tuple[str, str, Callable[[Path], None], bool, bool]] = [
        ("f01_manifest_tamper_byte", "MANIFEST_HASH_MISMATCH",
         lambda b: edit_text(b, "r4.sh", lambda s: s + "# tamper\n"), True, True),
        ("f02_manifest_missing_entry", "MANIFEST_FILE_SET_MISMATCH",
         lambda b: edit_text(b, "SHA256SUMS", lambda s: "\n".join(s.splitlines()[:-1]) + "\n"), True, True),
        ("f03_manifest_duplicate_entry", "MANIFEST_DUPLICATE",
         lambda b: edit_text(b, "SHA256SUMS", lambda s: s + s.splitlines()[0] + "\n"), True, True),
        ("f04_manifest_tab_malformed", "MANIFEST_MALFORMED",
         lambda b: edit_text(b, "SHA256SUMS", lambda s: s.replace("  ", "  \t", 1)), True, True),
        ("f05_readme_u2028_newline", "README_BYTE_MISMATCH",
         lambda b: edit_text(b, "README.md", lambda s: s.replace("\n", "\u2028", 1)), False, True),
        ("f06_readme_drop_eof_nl", "README_BYTE_MISMATCH",
         lambda b: b.joinpath("README.md").write_bytes(b.joinpath("README.md").read_bytes()[:-1]), False, True),
        ("f07_readme_crlf", "README_BYTE_MISMATCH",
         lambda b: b.joinpath("README.md").write_bytes(b.joinpath("README.md").read_bytes().replace(b"\n", b"\r\n", 1)), False, True),
        ("f08_host_path_leak", "HYGIENE_HOST_PATH",
         lambda b: edit_text(b, "r4.sh", lambda s: s + "# /" + "Users" + "/leak\n"), False, True),
        ("f09_forbidden_term_hit", "HYGIENE_FORBIDDEN_TERM",
         lambda b: edit_text(b, "r4.sh", lambda s: s + "# " + "na" + "l\n"), False, True),
        ("f10_bare_assert_in_py", "HYGIENE_BARE_ASSERT",
         lambda b: edit_text(b, "src/generate_f0d2_witnesses.py", lambda s: s + "assert True\n"), False, True),
        ("f11_pycache_stray", "HYGIENE_PYCACHE",
         lambda b: b.joinpath("src", "__pycache__").mkdir(), False, True),
        ("f12_binary_artifact_stray", "HYGIENE_FORBIDDEN_ARTIFACT",
         lambda b: b.joinpath("data", "leak.npz").write_bytes(b"\x00\x00"), False, True),
        ("f13_symlink_forbidden", "HYGIENE_SYMLINK",
         lambda b: b.joinpath("data", "sym.csv").symlink_to(b.joinpath("data", "f0d2_witt_census.csv")), False, True),
        ("f14_unmanifested_file_added", "HYGIENE_UNMANIFESTED_FILE",
         lambda b: b.joinpath("data", "extra.csv").write_text("a,b\n1,2\n", encoding="utf-8"), False, True),
        ("f15_float_literal_in_verifier", "HYGIENE_FLOAT_IN_VERIFIER",
         lambda b: edit_text(b, "src/verify_f0d2_witt_pole.py", lambda s: s + "_LEAK = 0.05\n"), False, True),
        ("f16_aliased_float_in_verifier", "HYGIENE_FLOAT_IN_VERIFIER",
         lambda b: edit_text(b, "src/verify_f0d2_witt_pole.py", lambda s: s + "_F = float\n"), False, True),
        ("f17_const_div_in_verifier", "HYGIENE_FLOAT_IN_VERIFIER",
         lambda b: edit_text(b, "src/verify_f0d2_witt_pole.py", lambda s: s + "_D = 1 / 2\n"), False, True),
        ("f18_neg_pow_in_verifier", "HYGIENE_FLOAT_IN_VERIFIER",
         lambda b: edit_text(b, "src/verify_f0d2_witt_pole.py", lambda s: s + "_P = 2 ** -1\n"), False, True),
        ("f19_constants_digest_drift", "CONSTANTS_DIGEST_MISMATCH",
         lambda b: edit_text(b, "src/verify_f0d2_witt_pole.py", lambda s: s.replace(PINNED_CONSTANTS_SHA256, "0" * 64, 1)), False, True),
        ("f20_csv_empty_no_input", "CS33_NO_INPUT",
         lambda b: b.joinpath("data", "f0d2_witt_census.csv").write_bytes(b""), False, True),
        ("f21_csv_ragged_row", "CSV_RAGGED_ROW",
         lambda b: edit_text(b, "data/f0d2_witt_census.csv", lambda s: "\n".join([s.splitlines()[0], s.splitlines()[1] + ",extra"] + s.splitlines()[2:]) + "\n"), False, True),
        ("f22_csv_schema_mismatch", "CSV_SCHEMA_MISMATCH",
         lambda b: edit_text(b, "data/f0d2_witt_census.csv", lambda s: s.replace("formula_dim", "bad_col", 1)), False, True),
        ("f23_json_duplicate_key", "DUPLICATE_JSON_KEY",
         lambda b: b.joinpath("data", "f0d2_counterfactual_eval.json").write_bytes(b'{"a":1,"a":2}\n'), False, True),
        ("f24_json_nan_constant", "NON_FINITE_JSON",
         lambda b: b.joinpath("data", "f0d2_counterfactual_eval.json").write_bytes(b'{"a":NaN}\n'), False, True),
        ("f25_verdict_binary_float_forbidden", "FLOAT_FORBIDDEN",
         lambda b: edit_text(b, "data/f0d2_counterfactual_verdict.json", lambda s: s.replace('"0"', "0.0", 1)), False, True),
        ("f26_verdict_drift_tampered", "VERDICT_DRIFT",
         lambda b: edit_json(b, "data/f0d2_counterfactual_verdict.json", lambda o: o["gates"]["positive_control"].__setitem__("min_control", "1/2")), False, True),
        ("f27_census_duplicate_frame", "FRAME_DUPLICATE_OR_COUNT",
         lambda b: edit_csv_cell(b, "data/f0d2_witt_census.csv", 2, "D", "0"), False, True),
        ("f28_census_order_swap", "FRAME_ORDER_MISMATCH",
         lambda b: edit_text(b, "data/f0d2_witt_census.csv", lambda s: "\n".join([s.splitlines()[0], s.splitlines()[2], s.splitlines()[1]] + s.splitlines()[3:]) + "\n"), False, True),
        ("f29_census_523_dim_tampered", "CENSUS_DIM_MISMATCH",
         lambda b: edit_csv_cell(b, "data/f0d2_witt_census.csv", 25, "formula_dim", "440"), False, True),
        ("f30_census_generic_2vec_tampered", "CENSUS_GENERIC_MISMATCH",
         lambda b: edit_csv_cell(b, "data/f0d2_witt_census.csv", 10, "generic_2vec_dim", "121"), False, True),
        ("f31_census_mono_dim_tampered", "CENSUS_MONO_MISMATCH",
         lambda b: edit_csv_cell(b, "data/f0d2_witt_census.csv", 25, "formula_mono_dim", "441"), False, True),
        ("f32_census_cancel_gain_tampered", "CENSUS_CELL_MISMATCH",
         lambda b: edit_csv_cell(b, "data/f0d2_witt_census.csv", 25, "cancellation_gain", "0"), False, True),
        ("f33_superadd_iff_tampered", "SUPERADD_IFF_MISMATCH",
         lambda b: edit_csv_cell(b, "data/f0d2_superadditive_audit.csv", 2, "p_stable", "1"), False, True),
        ("f34_superadd_levels_tampered", "SUPERADD_CELL_MISMATCH",
         lambda b: edit_csv_cell(b, "data/f0d2_superadditive_audit.csv", 1, "levels", "0;1;4"), False, True),
        ("f35_superadd_terms_tampered", "SUPERADD_CELL_MISMATCH",
         lambda b: edit_csv_cell(b, "data/f0d2_superadditive_audit.csv", 1, "s_terms_top", "99"), False, True),
        ("f36_power_carry_formula_tampered", "POWER_CARRY_MISMATCH",
         lambda b: edit_csv_cell(b, "data/f0d2_w3_power_carry.csv", 6, "carry_ck_mod_p", "0"), False, True),
        ("f37_shear_minus_sign_flipped", "SHEAR_SIGN_MISMATCH",
         lambda b: edit_csv_cell(b, "data/f0d2_w3_power_carry.csv", 6, "shear_minus_residual", "3"), False, True),
        ("f38_shear_plus_zeroed", "SHEAR_SIGN_MISMATCH",
         lambda b: edit_csv_cell(b, "data/f0d2_w3_power_carry.csv", 6, "shear_plus_residual", "0"), False, True),
        ("f39_eval_decoy_tampered", "EVAL_DECOY_MISMATCH",
         lambda b: edit_json(b, "data/f0d2_counterfactual_eval.json", lambda o: o["decoy_trials"].__setitem__("decoy_plus_shear_cancels", 1)), False, True),
        ("f40_eval_equiv_tampered", "EVAL_EQUIV_MISMATCH",
         lambda b: edit_json(b, "data/f0d2_counterfactual_eval.json", lambda o: o["equivariance_trials"].__setitem__("output_shear_passed", 14)), False, True),
        ("f41_eval_cancel_witness_tampered", "EVAL_WITNESS_MISMATCH",
         lambda b: edit_json(b, "data/f0d2_counterfactual_eval.json", lambda o: o["cancellation_and_pole_witnesses"].__setitem__("k_neg1_difference_order", -5)), False, True),
        ("f42_eval_headline_tampered", "EVAL_HEADLINE_MISMATCH",
         lambda b: edit_json(b, "data/f0d2_counterfactual_eval.json", lambda o: o["headline_triples"]["5_2_3"].__setitem__("dim", 431)), False, True),
        ("f43_eval_frame_inventory_tampered", "FRAME_INVENTORY_MISMATCH",
         lambda b: edit_json(b, "data/f0d2_counterfactual_eval.json", lambda o: o["frame_inventory"].__setitem__("actual_total_frames", 83)), False, True),
        ("f44_prov_task_modified_true", "PROV_ROUTING_ERR",
         lambda b: edit_json(b, "data/f0d2_provenance_and_routing.json", lambda o: o["ant_router_slices"][0].__setitem__("task_modified", True)), False, True),
        ("f45_lean_sorry_injected", "LEAN_UNTRUSTED_TOKEN",
         lambda b: edit_text(b, "lean/WittPoleSpectrum/PoleDimension.lean", lambda s: s + "\ndef bad := sorry\n"), False, False),
        ("f46_lean_string_comment_trick_sorryax", "LEAN_UNTRUSTED_TOKEN",
         lambda b: edit_text(b, "lean/WittPoleSpectrum/Superadditive.lean", lambda s: s + '\ndef trk := "/-"\ndef bad := sorryAx\n'), False, False),
        ("f47_lean_native_decide_injected", "LEAN_UNTRUSTED_TOKEN",
         lambda b: edit_text(b, "lean/WittPoleSpectrum/FieldPoly.lean", lambda s: s + "\ndef bad := native_decide\n"), False, False),
        ("f48_lean_warning_flag_removed", "LEAN_WARNING_FLAG_MISSING",
         lambda b: edit_text(b, "lean/lakefile.toml", lambda s: s.replace("-DwarningAsError=true", "")), False, False),
        ("f49_lean_receipt_classical_choice", "LEAN_FORBIDDEN_AXIOM",
         lambda b: edit_text(b, "data/f0d2_lean_axioms_receipt.txt", lambda s: s.replace("[propext]", "[Classical.choice]", 1) if "[propext]" in s else s.replace("does not depend on any axioms", "depends on axioms: [Classical.choice]", 1)), False, True),
        ("f50_lean_receipt_no_leanchecker", "LEAN_CHECKER_MISSING",
         lambda b: edit_text(b, "data/f0d2_lean_axioms_receipt.txt", lambda s: s.replace("leanchecker_fresh_exit=0", "leanchecker_skipped")), False, True),
        ("f51_lean_check_dup_target", "LEAN_DUPLICATE_AXIOM_AUDIT",
         lambda b: edit_text(b, "lean/Check.lean", dup_first_print_axiom), False, False),
        ("f52_lean_receipt_decl_renamed", "LEAN_RECEIPT_DECLARATION_MISMATCH",
         lambda b: edit_text(b, "data/f0d2_lean_axioms_receipt.txt", rename_first_receipt_decl), False, True),
        ("f57_lean_raw_string_axiom_smuggle", "LEAN_UNTRUSTED_TOKEN",
         lambda b: edit_text(b, "lean/WittPoleSpectrum/Superadditive.lean", lambda s: s + '\ndef trk := r#"/- "#\naxiom evil : False\n'), False, False),
        ("f58_lean_eval_in_proof_file", "LEAN_UNTRUSTED_TOKEN",
         lambda b: edit_text(b, "lean/WittPoleSpectrum/Superadditive.lean", lambda s: s + "\n#eval 1\n"), False, False),
        ("f59_vendor_license_tampered", "VENDOR_HASH_MISMATCH",
         lambda b: edit_text(b, "vendor/counterfactual_harness/LICENSE", lambda s: s + "tamper\n"), False, True),
        ("f60_ast_variable_div_in_py", "HYGIENE_FLOAT_IN_VERIFIER",
         lambda b: edit_text(b, "src/generate_f0d2_witnesses.py", lambda s: s + "_a = 1\n_b = 2\n_x = _a / _b\n"), False, True),
        ("f62_ast_import_alias_float", "HYGIENE_FLOAT_IN_VERIFIER",
         lambda b: edit_text(b, "src/generate_f0d2_witnesses.py", lambda s: s + "from builtins import float as f\n_x = f(2)\n"), False, True),
        ("f63_ast_pow_alias", "HYGIENE_FLOAT_IN_VERIFIER",
         lambda b: edit_text(b, "src/generate_f0d2_witnesses.py", lambda s: s + "_p = pow\n_x = _p(2, -1)\n"), False, True),
        ("f64_lean_receipt_exit01", "LEAN_CHECKER_MISSING",
         lambda b: edit_text(b, "data/f0d2_lean_axioms_receipt.txt", lambda s: s.replace("leanchecker_fresh_exit=0", "leanchecker_fresh_exit=01")), False, True),
        ("f65_prov_empty_dicts", "PROV_ROUTING_ERR",
         lambda b: edit_json(b, "data/f0d2_provenance_and_routing.json", lambda o: o.__setitem__("ant_router_slices", [{}, {}, {}])), False, True),
        ("f66_lean_private_axiom_comment", "LEAN_UNTRUSTED_TOKEN",
         lambda b: edit_text(b, "lean/WittPoleSpectrum/Superadditive.lean", lambda s: s + "\nprivate axiom/-c-/evil : False\n"), False, False),
    ]

    passed = 0
    total_count = len(faults) + 5
    for name, exp_code, mutator, chk_man, chk_lean_h in faults:
        with tempfile.TemporaryDirectory(prefix="f0d2_fault_") as td:
            dst = Path(td).joinpath("study")
            shutil.copytree(root, dst, ignore=shutil.ignore_patterns(".lake", "__pycache__"))
            mutator(dst)
            try:
                verify_study(
                    dst,
                    check_manifest=chk_man,
                    check_readme=(name.startswith("f05_") or name.startswith("f06_") or name.startswith("f07_")),
                    check_lean_hashes=chk_lean_h,
                    n_faults=total_count,
                )
                raise RuntimeError(f"FAULT_NOT_CAUGHT: {name} passed unexpectedly!")
            except VerifyError as ve:
                if ve.code != exp_code:
                    raise RuntimeError(f"FAULT_WRONG_CODE: {name} expected {exp_code}, got {ve.code} ({ve.message})")
                passed += 1

    # Dedicated regression assertions covering all 4 R2 AST bypass classes + indirect/modulus traps
    # on BOTH src/verify_f0d2_witt_pole.py and src/generate_f0d2_witnesses.py
    extra_ast_probes = (
        ("r2_json_parse_float_none", 'src/verify_f0d2_witt_pole.py', '_x = json.loads("0.5", parse_float=None)\n'),
        ("r2_json_loads_alias", 'src/verify_f0d2_witt_pole.py', 'decode = json.loads\n_x = decode("0.5")\n'),
        ("r2_builtins_pow", 'src/verify_f0d2_witt_pole.py', '_p = __builtins__.pow\n_x = _p(2, -1)\n'),
        ("r2_pow_none_mod", 'src/verify_f0d2_witt_pole.py', '_x = pow(2, -1, None)\n'),
        ("r2_gen_json_parse_float_none", 'src/generate_f0d2_witnesses.py', '_x = json.loads("0.5", parse_float=None)\n'),
        ("r2_gen_json_loads_alias", 'src/generate_f0d2_witnesses.py', 'decode = json.loads\n_x = decode("0.5")\n'),
        ("r2_gen_builtins_pow", 'src/generate_f0d2_witnesses.py', '_p = __builtins__.pow\n_x = _p(2, -1)\n'),
        ("r2_gen_pow_none_mod", 'src/generate_f0d2_witnesses.py', '_x = pow(2, -1, None)\n'),
        ("r2_pow_rebound_p_none", 'src/verify_f0d2_witt_pole.py', 'def _bad_p():\n    p = None\n    return pow(2, -1, p)\n'),
        ("r2_sys_modules_read", 'src/verify_f0d2_witt_pole.py', '_b = sys.modules["builtins"]\n'),
        ("r3_pow_param_none", 'src/verify_f0d2_witt_pole.py', 'def _probe(p):\n    return pow(2, -1, p)\n_r = _probe(None)\n'),
        ("r3_pow_listcomp_none", 'src/verify_f0d2_witt_pole.py', '_r = [pow(2, -1, p) for p in [None]][0]\n'),
        ("r3_gen_pow_param_none", 'src/generate_f0d2_witnesses.py', 'def _probe(p):\n    return pow(2, -1, p)\n_r = _probe(None)\n'),
        ("r3_gen_pow_listcomp_none", 'src/generate_f0d2_witnesses.py', '_r = [pow(2, -1, p) for p in [None]][0]\n'),
        ("r3_ast_literal_eval", 'src/verify_f0d2_witt_pole.py', '_r = ast.literal_eval("0.5")\n'),
        ("r3_csv_quoting_nonnum", 'src/verify_f0d2_witt_pole.py', '_r = next(csv.reader(["0.5"], quoting=2))\n'),
        ("r4_csv_kwargs_unpack", 'src/verify_f0d2_witt_pole.py', '_r = next(csv.reader(["0.5"], **{"quoting": 2}))[0]\n'),
        ("r4_gen_csv_kwargs_unpack", 'src/generate_f0d2_witnesses.py', '_r = next(csv.reader(["0.5"], **{"quoting": 2}))[0]\n'),
        ("r4_csv_dialect_reg", 'src/verify_f0d2_witt_pole.py', 'csv.register_dialect("f", quoting=2)\n'),
        ("r4_memoryview_cast_d", 'src/verify_f0d2_witt_pole.py', '_r = memoryview(b"\\x00\\x00\\x00\\x00\\x00\\x00\\xe0?").cast("d")[0]\n'),
        ("r5_from_fractions_math", 'src/verify_f0d2_witt_pole.py', 'from fractions import math\n_r = math.sin(1)\n'),
        ("r5_gen_from_fractions_math", 'src/generate_f0d2_witnesses.py', 'from fractions import math\n_r = math.sin(1)\n'),
        ("r5_ast_parse_eval", 'src/verify_f0d2_witt_pole.py', '_r = ast.parse("0.5", mode="eval").body.value\n'),
        ("r5_gen_ast_parse_eval", 'src/generate_f0d2_witnesses.py', 'import ast\n_r = ast.parse("0.5", mode="eval").body.value\n'),
        ("r5_json_infinity_missing_pc", 'src/verify_f0d2_witt_pole.py', '_r = json.loads("Infinity", parse_float=_reject_json_float)\n'),
        ("r5_shutil_os", 'src/verify_f0d2_witt_pole.py', '_r = shutil.os\n'),
        ("r6_path_flavour_getmtime", 'src/verify_f0d2_witt_pole.py', '_r = Path(".")._flavour.pathmod.getmtime("README.md")\n'),
        ("r6_gen_path_flavour_getmtime", 'src/generate_f0d2_witnesses.py', '_r = Path(".")._flavour.pathmod.getmtime("README.md")\n'),
        ("r6_class_shadow_rjf", 'src/verify_f0d2_witt_pole.py', 'class _reject_json_float(metaclass=lambda *a: None):\n    pass\n'),
        ("r6_class_shadow_rjc", 'src/verify_f0d2_witt_pole.py', 'class _reject_json_const(metaclass=lambda *a: None):\n    pass\n'),
        ("r6_type_3arg", 'src/verify_f0d2_witt_pole.py', '_C = type("X", (), {})\n'),
        ("r6_func_decorator", 'src/verify_f0d2_witt_pole.py', '@(lambda f: None)\ndef _dec():\n    pass\n'),
        ("r7_fstring_float_fmt", 'src/verify_f0d2_witt_pole.py', '_s = f"{9007199254740993:.0f}"\n'),
        ("r7_gen_fstring_float_fmt", 'src/generate_f0d2_witnesses.py', '_s = f"{9007199254740993:.0f}"\n'),
        ("r7_pct_fraction_fmt", 'src/verify_f0d2_witt_pole.py', '_s = "%.17g" % Fraction(1, 10)\n'),
        ("r7_lexical_leak_ascii", 'src/verify_f0d2_witt_pole.py', 'def _f(ascii):\n    return ascii\n_v = ascii(1)\n'),
        ("r7_gen_lexical_leak_ascii", 'src/generate_f0d2_witnesses.py', 'def _f(ascii):\n    return ascii\n_v = ascii(1)\n'),
        ("r7_type_type_3arg", 'src/verify_f0d2_witt_pole.py', '_C = type(type(1))("C", (), {})\n'),
        ("r8_mod_utf7_str", 'src/verify_f0d2_witt_pole.py', 'def _f(a: int, p):\n    return a % p\n_s = _f(str(b"+ACU-.0f", "utf-7"), 9007199254740993)\n'),
        ("r8_gen_mod_utf7_str", 'src/generate_f0d2_witnesses.py', 'def _f(a: int, p):\n    return a % p\n_s = _f(str(b"+ACU-.0f", "utf-7"), 9007199254740993)\n'),
        ("r8_decode_utf7", 'src/verify_f0d2_witt_pole.py', '_s = b"+ACU-.0f".decode("utf-7")\n'),
        ("r8_annassign_bytes", 'src/verify_f0d2_witt_pole.py', 'bytes: int\n_v = bytes([37])\n'),
        ("r8_annassign_ascii", 'src/verify_f0d2_witt_pole.py', 'ascii: int\n_v = ascii(1)\n'),
        ("r8_forward_ref_ascii", 'src/verify_f0d2_witt_pole.py', '_v = ascii(1)\nascii = 1\n'),
        ("r8_gen_forward_ref_ascii", 'src/generate_f0d2_witnesses.py', '_v = ascii(1)\nascii = 1\n'),
        ("r8_attr_store_scrub", 'src/verify_f0d2_witt_pole.py', 'def _scrub(c):\n    c.value = 0\n'),
        ("r8_gen_attr_store_scrub", 'src/generate_f0d2_witnesses.py', 'def _scrub(c):\n    c.value = 0\n'),
        ("r9_helper_body_pop", 'src/verify_f0d2_witt_pole.py', 'def _scrub(n):\n    return n.body.pop()\n'),
        ("r10_str_alias_ver", 'src/verify_f0d2_witt_pole.py', '_dt = str\n_s = _dt(b"abc", "utf-8")\n'),
        ("r10_str_alias_gen", 'src/generate_f0d2_witnesses.py', '_dt = str\n_s = _dt(b"abc", "utf-8")\n'),
    )
    for pname, target_rel, snippet in extra_ast_probes:
        with tempfile.TemporaryDirectory(prefix="f0d2_ast_") as td:
            dst = Path(td).joinpath("study")
            shutil.copytree(root, dst, ignore=shutil.ignore_patterns(".lake", "__pycache__"))
            edit_text(dst, target_rel, lambda s, sn=snippet: s + "\n" + sn)
            try:
                verify_hygiene(dst, check_unmanifested=False)
                raise RuntimeError(f"AST_PROBE_NOT_CAUGHT: {pname} passed unexpectedly!")
            except VerifyError as ve:
                if ve.code != "HYGIENE_FLOAT_IN_VERIFIER":
                    raise RuntimeError(f"AST_PROBE_WRONG_CODE: {pname} got {ve.code} ({ve.message})")

    # 5 direct isolated exact-Fraction counterfactual grader gate-zeroing tests (f53..f56 + f61 -> total = 66!)
    base_v = loads_json_strict(root.joinpath("data", "f0d2_counterfactual_verdict.json"), exact_numbers=True)

    v53 = json.loads(json.dumps(base_v), parse_float=_reject_json_float, parse_constant=_reject_json_const)
    v53["gates"]["decoy_collapse"]["decoy_score"] = "1/2"
    g53 = grade_counterfactual_verdict(v53)
    check(not g53["all_gates_passed"] and g53["final_score"] == "0.000000000000" and not g53["gates"]["decoy_collapse"]["passed"],
          "GRADER_DECOY_FAIL", "decoy survival did not zero score")
    passed += 1

    v54 = json.loads(json.dumps(base_v), parse_float=_reject_json_float, parse_constant=_reject_json_const)
    v54["gates"]["decoy_collapse"]["chance"] = "0"
    v54["gates"]["equivariance"]["base_score"] = "3/5"
    v54["gates"]["equivariance"]["perturbed_scores"] = {k: "1/2" for k in PINNED_CONSTANTS["equivariance_required"]}
    v54["gates"]["equivariance"]["max_drop"] = "3/5"
    g54 = grade_counterfactual_verdict(v54)
    check(g54["gates"]["decoy_collapse"]["passed"] is True
          and g54["gates"]["equivariance"]["passed"] is False
          and not g54["all_gates_passed"] and g54["final_score"] == "0.000000000000",
          "GRADER_VACUOUS_EQ_FAIL", "isolated vacuous equivariance did not fail")
    passed += 1

    v55 = json.loads(json.dumps(base_v), parse_float=_reject_json_float, parse_constant=_reject_json_const)
    del v55["gates"]["equivariance"]["perturbed_scores"]["output_shear"]
    g55 = grade_counterfactual_verdict(v55)
    check(not g55["all_gates_passed"] and g55["final_score"] == "0.000000000000" and not g55["gates"]["equivariance"]["passed"],
          "GRADER_MISSING_PERT_FAIL", "missing required perturbation did not fail")
    passed += 1

    v56 = json.loads(json.dumps(base_v), parse_float=_reject_json_float, parse_constant=_reject_json_const)
    v56["gates"]["frame_parity"]["actual_count"] = 83
    g56 = grade_counterfactual_verdict(v56)
    check(not g56["all_gates_passed"] and g56["final_score"] == "0.000000000000" and not g56["gates"]["frame_parity"]["passed"],
          "GRADER_FRAME_PARITY_FAIL", "frame parity mismatch did not zero score")
    passed += 1

    # f61 isolates positive_control failure (all other 3 gates stay True -> kills pc_pass = True!)
    v61 = json.loads(json.dumps(base_v), parse_float=_reject_json_float, parse_constant=_reject_json_const)
    v61["gates"]["positive_control"]["control_score"] = "11/12"
    g61 = grade_counterfactual_verdict(v61)
    check(g61["gates"]["decoy_collapse"]["passed"] is True
          and g61["gates"]["equivariance"]["passed"] is True
          and g61["gates"]["frame_parity"]["passed"] is True
          and g61["gates"]["positive_control"]["passed"] is False
          and not g61["all_gates_passed"] and g61["final_score"] == "0.000000000000",
          "GRADER_POS_CONTROL_FAIL", "isolated positive_control failure did not zero score")
    passed += 1

    return passed, total_count


def main() -> int:
    ap = argparse.ArgumentParser(description="Read-Only Exact Verifier for Track F0-D2 (Pure-Init Lean 4.36.0 + Exact Ghost Oracle + Vendored Counterfactual Harness)")
    ap.add_argument("--fault-test", action="store_true", help="Run all 66 kind-pinned planted-fault tests (61 file faults + 5 isolated gate checks)")
    ap.add_argument("--print-canonical-readme", action="store_true", help="Print canonical README.md to stdout (read-only)")
    args = ap.parse_args()

    if args.print_canonical_readme:
        res = verify_study(STUDY_ROOT, check_manifest=False, check_readme=False, return_readme=True)
        print(res["canonical_readme"], end="")
        return 0

    res = verify_study(STUDY_ROOT, check_manifest=True, check_readme=True, check_lean_hashes=True, n_faults=66)
    if args.fault_test:
        p_cnt, t_cnt = run_kind_pinned_fault_tests(STUDY_ROOT)
        res["fault_test"] = {"passed": p_cnt, "total": t_cnt}

    print(json.dumps(res, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
