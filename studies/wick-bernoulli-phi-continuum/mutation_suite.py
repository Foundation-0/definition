#!/usr/bin/env python3
"""Mutation tests for verify_wick_continuum_phi.py (stdlib only, no floats, no assert statements).

Each mutation edits one line of the verifier so that one published claim is computed wrongly.
A mutation counts as killed only when the mutated verifier stops on its own require() check.
A crash of any other kind, a changed hash, or a changed printout does not count as a kill.

  M01..M12  one per published claim; the edited lines also exist in the first version (b5936ad9)
  N01..     controls added after review; the edited lines exist only in the current version

  python3 -I -B mutation_suite.py                  all mutations on the verifier next to this file
  python3 -I -B mutation_suite.py --target FILE    M01..M12 only, on another copy (reports, never fails)
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import List, Tuple

MARK = "RuntimeError: WICK_PHI_THEOREM_FAIL: "

# (id, claim under test, exact source text, replacement)
CORE: List[Tuple[str, str, str, str]] = [
    ("M01", "kernel coefficient c_6",
     "c_coeffs.append(cn)", "c_coeffs.append(cn if n < 6 else 2 * cn)"),
    ("M02", "C_4 error falls 4x per doubling of B",
     "diff_to_c4 = abs(b4_rem - c4_mid)", "diff_to_c4 = abs(b4_rem - c4_mid) * (1 if b_cap == 64 else 3)"),
    ("M03", "C_4 closed form",
     "return (t ** 3) * (3 * t - 8) /", "return (t ** 3) * (3 * t - 7) /"),
    ("M04", "Steklov constant 2*pi^2/15",
     "c4_stek_lo = Fraction(2, 15)", "c4_stek_lo = Fraction(2, 17)"),
    ("M05", "clock-rate dissipation formula",
     "sdot = (v_cur - v_nxt) / eta_q", "sdot = (v_cur - v_nxt) / eta_q + gnorm2"),
    ("M06", "star discrepancy formula",
     "d2 = abs(Fraction(i + 1, n) - x)", "d2 = abs(Fraction(i, n) - x)"),
    ("M07", "discrepancy rows use the golden ratio",
     "pts_phi = [frac_part(k * inv_phi_mid)", "pts_phi = [frac_part(k * pi_mid)"),
    ("M08", "small-divisor window is q = 1..113",
     "for q in range(1, 114):", "for q in range(1, 1001):"),
    ("M09", "small-divisor weight is q, not q^2",
     "v_phi = q * dist_to_int(q * inv_phi_mid)", "v_phi = q * q * dist_to_int(q * inv_phi_mid)"),
    ("M10", "quadrature rows use the golden ratio",
     "exact_cos_2pi_frac(frac_part(k * inv_phi_mid))", "exact_cos_2pi_frac(frac_part(k * pi_mid))"),
    ("M11", "two-gap ratio at N = 13",
     "gap_ratio = g_max / g_min", "gap_ratio = g_min / g_max"),
    ("M12", "norm of 2 + 3*phi",
     "norm_v120 = 2 * 2 + 2 * 3 - 3 * 3", "norm_v120 = 2 * 2 + 2 * 3 + 3 * 3"),
]

ADDED: List[Tuple[str, str, str, str]] = [
    ("N01", "matched uniform grid has the same N",
     "[Fraction(k, n_pts) for k in range(n_pts)]", "[Fraction(k, n_pts + 1) for k in range(n_pts)]"),
    ("N02", "sqrt(2) row uses sqrt(2)",
     "Surd(Fraction(-1), Fraction(1), 2), 1, 113)", "Surd(Fraction(-1), Fraction(1), 3), 1, 113)"),
    ("N03", "phi floor is 1/phi^2, not 1/sqrt(5)",
     "phi_floor == inv_phi_sq", "phi_floor == Surd(Fraction(0), Fraction(1, 5), 5)"),
    ("N04", "Hurwitz constant is 1/sqrt(5)",
     "inv_sqrt5 = Surd(Fraction(0), Fraction(1, 5), 5)", "inv_sqrt5 = inv_phi_sq"),
    ("N05", "window split sits at q = 112 / 113",
     "for q_max in (6, 112, 113):", "for q_max in (6, 113, 113):"),
    ("N06", "18.19x drop between q = 112 and q = 113",
     "pi_jump = pi_floor_at[112] / pi_floor_at[113]", "pi_jump = pi_floor_at[6] / pi_floor_at[113]"),
    ("N07", "median floor interval width is c/q^2",
     "Fraction(p, q) + c / (q * q))", "Fraction(p, q) + c / q)"),
    ("N08", "pi partial quotients",
     "for _ in range(5):", "for _ in range(4):"),
    ("N09", "dissipation is zero at rest",
     "at_rest = dissipation_step(zero, zero)[0]", "at_rest = dissipation_step(one, zero)[0]"),
    ("N10", "rescaling factor is a positive mixture",
     "k_mix = Fraction(3, 7) * pi_mid + Fraction(4, 7) * phi_lo",
     "k_mix = Fraction(3, 7) * pi_mid - Fraction(4, 7) * phi_lo"),
    ("N11", "cosine is scaled correctly",
     "    num = Fraction(1)\n    den = 1\n", "    num = Fraction(2)\n    den = 1\n"),
    ("N12", "1/sqrt(5) uses the radicand 5",
     "inv_sqrt5 = Surd(Fraction(0), Fraction(1, 5), 5)", "inv_sqrt5 = Surd(Fraction(0), Fraction(1, 5), 6)"),
    ("N13", "hyperbolic kernel fourth-order contribution",
     "kernel_c4 = kap_mid * t_mid ** 4 / 240", "kernel_c4 = Fraction(0)"),
    ("N14", "queue/full-kernel gap is not zero",
     "full_kernel_gap = b_cap ** 4 * (ratio_b - kernel_queue)", "full_kernel_gap = Fraction(0)"),
]


def run_one(src: str, find: str, repl: str, tag: str, tmp: Path) -> Tuple[str, str]:
    hits = src.count(find)
    if hits != 1:
        return "ANCHOR", f"source text found {hits} times"
    path = tmp / f"{tag}.py"
    path.write_text(src.replace(find, repl), encoding="utf-8")
    flags = ["-I", "-B"] + ["-O"] * sys.flags.optimize + [f"-W{w}" for w in sys.warnoptions]
    env = {"PATH": os.environ.get("PATH", ""), "CUDA_VISIBLE_DEVICES": "", "PYTHONDONTWRITEBYTECODE": "1"}
    res = subprocess.run([sys.executable, *flags, str(path)], capture_output=True, text=True, env=env, check=False)
    if res.returncode == 0:
        return "SURVIVED", ""
    last = (res.stderr.strip().splitlines() or [""])[-1]
    if last.startswith(MARK):
        return "KILLED", last[len(MARK):]
    return "CRASH", last


def main() -> int:
    args = sys.argv[1:]
    external = len(args) == 2 and args[0] == "--target"
    if args and not external:
        print("usage: mutation_suite.py [--target FILE]", file=sys.stderr)
        return 2
    target = Path(args[1]) if external else Path(__file__).resolve().parent / "verify_wick_continuum_phi.py"
    src = target.read_text(encoding="utf-8")
    muts = CORE if external else CORE + ADDED
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        # Control: the unedited source must pass, otherwise every "kill" is meaningless.
        control = run_one(src + "\n# control\n", "# control\n", "# unedited\n", "control", tmp)
        if control[0] != "SURVIVED":
            print(f"CONTROL_FAILED {control}")
            return 1
        with ThreadPoolExecutor(max_workers=max(1, min(5, (os.cpu_count() or 1) // 3))) as pool:
            results = list(pool.map(lambda m: run_one(src, m[2], m[3], m[0], tmp), muts))
    for (tag, claim, _, _), (status, why) in zip(muts, results):
        print(f"{tag} {status:8} {claim}" + (f" | {why}" if why else ""))
    core = sum(r[0] == "KILLED" for r in results[:len(CORE)])
    print(f"CORE_KILLED={core}/{len(CORE)}")
    if external:
        return 0
    added = sum(r[0] == "KILLED" for r in results[len(CORE):])
    print(f"ADDED_KILLED={added}/{len(ADDED)}")
    return 0 if core == len(CORE) and added == len(ADDED) else 1


if __name__ == "__main__":
    sys.exit(main())
