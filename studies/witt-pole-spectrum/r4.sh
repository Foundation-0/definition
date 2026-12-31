#!/bin/sh
# Reproducible offline verification entrypoint (R4) for Track F0-D2:
#   1. Pre-Python bidirectional SHA256SUMS manifest completeness, .lake/symlink/path ban,
#      34/35 non-r4.sh full-bundle TREE_SHA pin, and pre-run verdict digest pin
#   2. 3-mode isolated Python (-I) parity check (-I -B, -I -O -B, -I -B -W error)
#      + vendored MIT counterfactual_harness CLI grade & 13/13 self-test cross-check
#   3. 66 kind-pinned planted-fault tests (each fault MUST fail with its exact error code)
#   4. Pure-Init Lean 4.36.0 fresh kernel verification (cold lake build -DwarningAsError=true,
#      Check.lean receipt diff, CheckSignatures.lean, KernelAudit.lean, leanchecker --fresh)
#   5. Post-run full SHA256SUMS + bidirectional file-set re-verification & .lake auto-cleanup
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$SCRIPT_DIR"

PY=${PYTHON:-/usr/bin/python3}
EXPECTED_TREE_SHA="0c0a8b35ab62f24b352d3a051b9381bb7528ff9a499cb0a2e7456bf353b7b732"
EXPECTED_VERDICT_SHA="b695ccf8ecc149f2e344061bd2b09aeebd40642d05f3a5894637a349fe851f09"

TMPDIR_R4=$(mktemp -d "${TMPDIR:-/tmp}/f0d2_r4.XXXXXX")
trap 'rm -rf "$TMPDIR_R4"' EXIT INT TERM

echo "[1/5] Verifying pre-Python bidirectional SHA256SUMS manifest and 34/35 bundle tree digest..."
if [ -e lean/.lake ] || [ -L lean/.lake ]; then
  echo "FAIL: pre-existing lean/.lake forbidden" >&2
  exit 1
fi
if [ -n "$(find . -type l)" ]; then
  echo "FAIL: symlink forbidden" >&2
  exit 1
fi
if grep -nvE '^[0-9a-f]{64}  [A-Za-z0-9_./-]+$' SHA256SUMS; then
  echo "FAIL: malformed SHA256SUMS line" >&2
  exit 1
fi
if grep -nE '(^| )\.\.(/|$)|/\.\.(/|$)|/SHA256SUMS$|  \.git(/|$)|/\.git(/|$)' SHA256SUMS; then
  echo "FAIL: forbidden path pattern in SHA256SUMS" >&2
  exit 1
fi
awk '{print $2}' SHA256SUMS | LC_ALL=C sort > "$TMPDIR_R4/manifest_files.txt"
find . ! -type d \
  ! -path './SHA256SUMS' \
  | sed 's|^\./||' | LC_ALL=C sort > "$TMPDIR_R4/disk_files.txt"
if ! diff -u "$TMPDIR_R4/manifest_files.txt" "$TMPDIR_R4/disk_files.txt"; then
  echo "FAIL: bidirectional manifest file-set mismatch (unmanifested or missing files)" >&2
  exit 1
fi
COUNT_MAN=$(wc -l < "$TMPDIR_R4/manifest_files.txt" | tr -d ' ')
if [ "$COUNT_MAN" -ne 35 ]; then
  echo "FAIL: expected 35 manifested files, got $COUNT_MAN" >&2
  exit 1
fi
shasum -a 256 --strict -c SHA256SUMS >/dev/null
cp SHA256SUMS "$TMPDIR_R4/SHA256SUMS.orig"
TREE_SHA=$(grep -v '  r4\.sh$' "$TMPDIR_R4/SHA256SUMS.orig" | LC_ALL=C sort -k2 | shasum -a 256 | awk '{print $1}')
if [ "$TREE_SHA" != "$EXPECTED_TREE_SHA" ]; then
  echo "FAIL: 34/35 non-r4.sh bundle tree digest drift ($TREE_SHA != $EXPECTED_TREE_SHA)" >&2
  exit 1
fi
VERDICT_BEFORE=$(shasum -a 256 data/f0d2_counterfactual_verdict.json | awk '{print $1}')
if [ "$VERDICT_BEFORE" != "$EXPECTED_VERDICT_SHA" ]; then
  echo "FAIL: pre-run verdict SHA-256 mismatch ($VERDICT_BEFORE != $EXPECTED_VERDICT_SHA)" >&2
  exit 1
fi
echo "Stage-1 pre-Python manifest & 34/35 tree pin PASS: tree_sha256=$TREE_SHA"

# Stage 1 confirmed lean/.lake was absent; auto-clean any build outputs created in Stage 4 on exit.
trap 'rm -rf "$TMPDIR_R4" "$SCRIPT_DIR/lean/.lake"' EXIT INT TERM

echo "[2/5] Verifying 3-mode isolated Python (-I) parity and vendored counterfactual-harness CLI..."
"$PY" -I -B src/verify_f0d2_witt_pole.py > "$TMPDIR_R4/out_normal.json"
"$PY" -I -O -B src/verify_f0d2_witt_pole.py > "$TMPDIR_R4/out_opt.json"
"$PY" -I -B -W error src/verify_f0d2_witt_pole.py > "$TMPDIR_R4/out_werr.json"
VERDICT_AFTER=$(shasum -a 256 data/f0d2_counterfactual_verdict.json | awk '{print $1}')
if [ "$VERDICT_BEFORE" != "$VERDICT_AFTER" ]; then
  echo "FAIL: verdict file mutated during read-only verification" >&2
  exit 1
fi
H_NORM=$(shasum -a 256 "$TMPDIR_R4/out_normal.json" | awk '{print $1}')
H_OPT=$(shasum -a 256 "$TMPDIR_R4/out_opt.json" | awk '{print $1}')
H_WERR=$(shasum -a 256 "$TMPDIR_R4/out_werr.json" | awk '{print $1}')
if [ "$H_NORM" != "$H_OPT" ] || [ "$H_NORM" != "$H_WERR" ]; then
  echo "FAIL: 3-mode Python -I stdout parity mismatch ($H_NORM / $H_OPT / $H_WERR)" >&2
  exit 1
fi
"$PY" -I -B -c '
import json, sys
from pathlib import Path
sys.path.insert(0, str(Path.cwd().joinpath("vendor")))
from counterfactual_harness.cli import main
raise SystemExit(main(["grade", "data/f0d2_counterfactual_verdict.json"]))
' > "$TMPDIR_R4/cli_grade.json"
"$PY" -I -B -c '
import json, sys
from pathlib import Path
def _no_flt(s):
    raise SystemExit(f"FAIL: binary float forbidden: {s}")
cli_g = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"), parse_float=_no_flt, parse_constant=_no_flt)
own_g = json.loads(Path(sys.argv[2]).read_text(encoding="utf-8"), parse_float=_no_flt, parse_constant=_no_flt)["counterfactual_grade"]
def exact_typed_eq(a, b):
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        return set(a.keys()) == set(b.keys()) and all(exact_typed_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        return len(a) == len(b) and all(exact_typed_eq(x, y) for x, y in zip(a, b))
    return a == b
if cli_g.get("verdict_sha256") != sys.argv[3]:
    raise SystemExit("FAIL: CLI verdict_sha256 mismatch")
if cli_g.get("final_score") != "1.000000000000" or cli_g.get("all_gates_passed") is not True or cli_g.get("score_is_exact") is not True:
    raise SystemExit("FAIL: CLI grade did not pass")
for fld in ("schema", "all_gates_passed", "eps", "slice_count", "normalized_slices",
            "smoothed_product", "ungated_score", "score_is_exact", "final_score"):
    if not exact_typed_eq(cli_g[fld], own_g[fld]):
        raise SystemExit(f"FAIL: CLI grade field mismatch on {fld}")
for gk in ("decoy_collapse", "equivariance", "positive_control", "frame_parity"):
    if not exact_typed_eq(cli_g["gates"][gk]["passed"], own_g["gates"][gk]["passed"]):
        raise SystemExit(f"FAIL: CLI gate passed mismatch on {gk}")
    if not exact_typed_eq(cli_g["gates"][gk]["metric"], own_g["gates"][gk]["metric"]):
        raise SystemExit(f"FAIL: CLI gate metric mismatch on {gk}")
' "$TMPDIR_R4/cli_grade.json" "$TMPDIR_R4/out_normal.json" "$EXPECTED_VERDICT_SHA"
echo "3-mode Python -I & vendored harness parity PASS: stdout_sha256=$H_NORM"

echo "[3/5] Running 66 kind-pinned planted-fault tests (--fault-test)..."
"$PY" -I -B src/verify_f0d2_witt_pole.py --fault-test > "$TMPDIR_R4/out_fault.json"
grep -q '"passed": 66' "$TMPDIR_R4/out_fault.json"
grep -q '"total": 66' "$TMPDIR_R4/out_fault.json"
echo "Kind-pinned fault-test PASS: 66/66"

echo "[4/5] Running Pure-Init Lean 4.36.0 fresh kernel verification..."
(
  cd lean
  LEAN_NUM_THREADS=1 lake build >/dev/null
  lake env lean Check.lean > "$TMPDIR_R4/live_check.txt"
  lake env lean CheckSignatures.lean
  lake env lean -DwarningAsError=true KernelAudit.lean > "$TMPDIR_R4/kernel_audit.txt"
  if ! grep -qx 'F0D2_KERNEL_AUDIT_ALL_1669_OK=1' "$TMPDIR_R4/kernel_audit.txt"; then
    echo "FAIL: KernelAudit.lean did not emit F0D2_KERNEL_AUDIT_ALL_1669_OK=1" >&2
    exit 1
  fi
  lake env leanchecker --fresh WittPoleSpectrum
  lake env leanchecker --fresh Check
  lake env leanchecker --fresh CheckSignatures
  printf 'leanchecker_fresh_exit=0\n' >> "$TMPDIR_R4/live_check.txt"
  if ! diff -u ../data/f0d2_lean_axioms_receipt.txt "$TMPDIR_R4/live_check.txt"; then
    echo "FAIL: live Check.lean output differs from data/f0d2_lean_axioms_receipt.txt" >&2
    exit 1
  fi
)
echo "Lean 4.36.0 KernelAudit (1,669 constants) & leanchecker --fresh PASS"

echo "[5/5] Cleaning lean/.lake and re-verifying SHA256SUMS immutability and bidirectional file set..."
rm -rf "$SCRIPT_DIR/lean/.lake"
if [ -e lean/.lake ] || [ -L lean/.lake ]; then
  echo "FAIL: lean/.lake still present after cleanup" >&2
  exit 1
fi
if [ -n "$(find . -type l)" ]; then
  echo "FAIL: post-run symlink detected" >&2
  exit 1
fi
if ! diff -u "$TMPDIR_R4/SHA256SUMS.orig" SHA256SUMS; then
  echo "FAIL: SHA256SUMS was modified or truncated during execution" >&2
  exit 1
fi
shasum -a 256 --strict -c "$TMPDIR_R4/SHA256SUMS.orig" >/dev/null
find . ! -type d \
  ! -path './SHA256SUMS' \
  | sed 's|^\./||' | LC_ALL=C sort > "$TMPDIR_R4/post_disk_files.txt"
if ! diff -u "$TMPDIR_R4/manifest_files.txt" "$TMPDIR_R4/post_disk_files.txt"; then
  echo "FAIL: post-run bidirectional file-set drift" >&2
  exit 1
fi
echo "R4_ALL_CHECKS_PASSED"
