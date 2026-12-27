#!/bin/sh
set -eu
CDPATH= cd "$(dirname "$0")"

exec python3 -I -B - <<'PY'
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys


def require(cond, msg, code):
    if not cond:
        raise SystemExit(f"{code}: {msg}")


def forbid_float(_):
    raise SystemExit("FLOAT_FORBIDDEN: binary float in mode output")


EXPECTED_VERDICT_SHA = "a4b05f8afd074e2c34c07a1dbcffc56dd3b4f188531b558e5563dd3cf323e844"
verdict_path = Path("verdict_f0c_spectrum.json")
require(verdict_path.is_file(), "missing shipped verdict file", "VERDICT_MISSING")
pre_verdict = verdict_path.read_bytes()
pre_verdict_sha = sha256(pre_verdict).hexdigest()
require(pre_verdict_sha == EXPECTED_VERDICT_SHA,
        f"shipped verdict SHA-256 drift ({pre_verdict_sha} != {EXPECTED_VERDICT_SHA})",
        "VERDICT_PARITY_FAILED")

modes = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
baseline = None
for mode in modes:
    child = subprocess.run(
        [sys.executable, *mode, "f0c_fault_suite.py"],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False,
    )
    label = " ".join(mode)
    if child.stderr:
        sys.stderr.buffer.write(child.stderr)
    require(child.returncode == 0 and not child.stderr,
            f"{label} exited {child.returncode} or wrote stderr", "MODE_FAILED")
    raw_verdict = verdict_path.read_bytes()
    require(raw_verdict == pre_verdict and sha256(raw_verdict).hexdigest() == pre_verdict_sha,
            f"{label} modified shipped verdict_f0c_spectrum.json", "VERDICT_PARITY_FAILED")
    if baseline is None:
        baseline = child.stdout
    require(bool(baseline) and child.stdout == baseline, f"{label} stdout differs", "STDOUT_PARITY_FAILED")

report = json.loads(baseline, parse_float=forbid_float)
spectrum, faults = report["spectrum"], report["faults"]
grade = spectrum["harness"]
require(spectrum["status"] == "PASS" and spectrum["upstream_core_pins"] == 8 and spectrum["helper_pins"] == 11,
        "missing verifier or digest checks", "EVIDENCE_FAILED")
require(grade["all_gates_passed"] and len(grade["gates"]) == 4
        and all(gate["passed"] for gate in grade["gates"].values())
        and grade["final_score"] == "1.000000000000"
        and grade["slice_count"] == 5 and set(grade["normalized_slices"].values()) == {"1"},
        "wrong gate results or slice scores", "GRADE_FAILED")
require(spectrum["chance_collapse"]["passed"] and spectrum["chance_collapse"]["metric"] == "0"
        and len(spectrum["decoy_scores"]) == 5 and set(spectrum["decoy_scores"].values()) == {"0"}
        and len(spectrum["perturbation_scores"]) == 4 and set(spectrum["perturbation_scores"].values()) == {"1"}
        and len(spectrum["positive_controls"]) == 3 and set(spectrum["positive_controls"].values()) == {"1"},
        "decoy, perturbation, or positive-control evidence is incomplete", "GRADE_FAILED")
require(spectrum["fourier_branches"] == {"exceeding_index": 344, "tighter_bound": 257}
        and spectrum["frame_counts"]["fourier_probe"] == 601
        and spectrum["frame_counts"]["ray"] == 14 * 125
        and spectrum["suite_frames"] == 45555 == sum(spectrum["frame_counts"].values()),
        "frame or Fourier coverage differs", "DROPPED_FRAME")
require(faults["status"] == "PASS" and faults["planted_faults"] == 45 and faults["clean_twins"] == 45
        and len(faults["killed"]) == 45 and set(faults["killed"]) == set(faults["accepted_twins"])
        and faults["distinct_error_codes"] == 26
        and set(faults["issues"]) == {"171", "172", "173", "174", "175"}
        and sum(faults["issues"].values()) == 45,
        "fault, clean twin, or issue coverage is incomplete", "FAULT_SUITE_FAILURE")
require(report["source_hygiene"]["python_files"] == 13 and report["source_hygiene"]["files"] == 17,
        "source checks are incomplete", "SOURCE_HYGIENE")

sys.stdout.buffer.write(baseline)
sys.stdout.flush()
print("PASS 3/3 isolated modes, byte-identical stdout and verdict, zero stderr")
print(f"stdout_sha256 {sha256(baseline).hexdigest()}")
PY
