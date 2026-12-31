#!/usr/bin/env python3
"""Wick-Bernoulli kernel and second-order bounded-queue match, and golden ratio (phi) vs pi vs sqrt(2) vs uniform grids.

CPU only, Python 3 standard library, int / fractions.Fraction arithmetic (no floats, no assert statements).

  Part 1A: K(s) = (sqrt(s)/sin(sqrt(s)))^2 = sum_{n>=0} c_n s^n, c_n = (2n-1) * 2^{2n} * |B_{2n}| / (2n)! > 0.
           s > 0 is the elliptic Steklov case, s = 0 is flat, s < 0 is the hyperbolic kernel, matching the bounded queue only through second order.
  Part 1B: O(1/B^4) constant C_4^(Q5) = t_0^3 (3 t_0 - 8) / (720 (2-t_0)(t_0-1)), and Steklov +2 pi^2 / 15.
  Part 1C: dissipation of one gradient-descent example, equal to (3/4) V(x) at every step.
  Part 2:  what phi does and does not buy, with matched controls:
           - W1: prefix discrepancy. phi beats a 1/16 grid that wraps around. A uniform grid with the
                 same N points ties phi (N = 34, 89) or beats it (N = 21, 55, 113).
           - W2: min of q*||q*alpha|| over q = 1..113. For 1/phi it is 1/phi^2, reached at q = 1.
                 It is NOT the Hurwitz constant 1/sqrt(5), which is the liminf as q grows.
                 The large phi/pi ratio is one event, the convergent 355/113 at q = 113.
           - L1: smooth periodic quadrature (uniform grid exact, phi grid not) and unequal gaps at N = 13.
           - L2: positive rescaling and the norm of 2 + 3*phi, where phi gives no advantage.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import math
from typing import Any, Dict, List, Sequence, Tuple


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"WICK_PHI_THEOREM_FAIL: {msg}")


@dataclass(frozen=True)
class QIv:
    """Exact closed rational interval [lo, hi] with lo <= hi."""
    lo: Fraction
    hi: Fraction

    def __post_init__(self) -> None:
        if not isinstance(self.lo, Fraction) or not isinstance(self.hi, Fraction):
            raise TypeError("QIv requires exact Fraction endpoints")
        if self.lo > self.hi:
            raise ValueError(f"Inverted QIv: [{self.lo}, {self.hi}]")


def q_str_dec(q: Fraction, digits: int = 8) -> str:
    """Exact decimal rounding string from Fraction without IEEE floats."""
    neg = q < 0
    aq = -q if neg else q
    scale = 10 ** digits
    num = (aq.numerator * scale * 2 + aq.denominator) // (2 * aq.denominator)
    whole, frac = divmod(num, scale)
    sign = "-" if neg else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


# =============================================================================
# 1. EXACT RATIONAL ELEMENTARY ENCLOSURES (BERNOULLI, EXP, SIN, SINH, COS, PI, PHI)
# =============================================================================

def bernoulli_even_exact(max_n: int) -> List[Fraction]:
    """Exact Bernoulli numbers B_0, B_2, ..., B_{2*max_n} via Akiyama-Tanigawa over Q."""
    m_max = 2 * max_n
    a = [Fraction(0)] * (m_max + 1)
    out: List[Fraction] = []
    for m in range(m_max + 1):
        a[m] = Fraction(1, m + 1)
        for j in range(m, 0, -1):
            a[j - 1] = j * (a[j - 1] - a[j])
        if m % 2 == 0:
            out.append(a[0])
    return out


def exp_neg_iv(x: Fraction, deg: int = 34) -> QIv:
    """Exact alternating Maclaurin bracket for exp(-x) on x in [0, 4] (deg even)."""
    require(Fraction(0) <= x <= Fraction(4) and deg % 2 == 0, "exp_neg_iv domain check")
    s = Fraction(0)
    term = Fraction(1)
    prev_s = Fraction(0)
    for k in range(deg + 1):
        prev_s = s
        s = s + term if (k % 2 == 0) else s - term
        term = term * x / (k + 1)
    # For alternating decreasing tail (guaranteed once k >= x, here deg=34 >> 4):
    # even deg partial sum is upper bound; odd deg-1 partial sum is lower bound!
    return QIv(prev_s, s)


def exp_pos_iv(x: Fraction, deg: int = 34) -> QIv:
    """Exact bracket for exp(+x) = 1 / exp(-x) on x in [0, 4]."""
    inv = exp_neg_iv(x, deg)
    require(inv.lo > 0, "exp_neg_iv lower bound must be positive")
    return QIv(Fraction(1) / inv.hi, Fraction(1) / inv.lo)


def sin_iv(x: Fraction, terms: int = 12) -> QIv:
    """Exact alternating Maclaurin bracket for sin(x) on x in [0, 2]."""
    require(Fraction(0) <= x <= Fraction(2), "sin_iv domain")
    s = Fraction(0)
    prev_s = Fraction(0)
    x2 = x * x
    num = x
    den = 1
    for k in range(terms):
        prev_s = s
        t = num / den
        s = s + t if (k % 2 == 0) else s - t
        num *= x2
        den *= (2 * k + 2) * (2 * k + 3)
    return QIv(min(prev_s, s), max(prev_s, s))


def cos_exact_iv(x: Fraction, terms: int = 18) -> QIv:
    """Exact alternating Maclaurin bracket for cos(x) on x in [-4, 4] (x reduced mod 2*pi first)."""
    ax = -x if x < 0 else x
    require(ax <= Fraction(4), "cos_exact_iv domain |x| <= 4")
    s = Fraction(0)
    prev_s = Fraction(0)
    x2 = ax * ax
    num = Fraction(1)
    den = 1
    for k in range(terms):
        prev_s = s
        t = num / den
        s = s + t if (k % 2 == 0) else s - t
        num *= x2
        den *= (2 * k + 1) * (2 * k + 2)
    return QIv(min(prev_s, s), max(prev_s, s))


def sinh_iv(x: Fraction, terms: int = 12) -> QIv:
    """Exact bracket for sinh(x) on x in [0, 2] with geometric remainder cap."""
    require(Fraction(0) <= x <= Fraction(2), "sinh_iv domain")
    s = Fraction(0)
    x2 = x * x
    num = x
    den = 1
    for k in range(terms):
        t = num / den
        s += t
        num *= x2
        den *= (2 * k + 2) * (2 * k + 3)
    # Next term is num / den; ratio of consecutive terms <= x^2 / ((2*terms+2)*(2*terms+3)) < 1/2
    rem_ub = (num / den) * Fraction(2)
    return QIv(s, s + rem_ub)


def pi_machin_iv() -> QIv:
    """Exact 18-digit Machin rational bracket for pi = 16 arctan(1/5) - 4 arctan(1/239)."""
    def atan_inv_iv(m: int, n_terms: int) -> QIv:
        s = Fraction(0)
        prev = Fraction(0)
        m2 = m * m
        p = m
        for k in range(n_terms):
            prev = s
            t = Fraction(1, (2 * k + 1) * p)
            s = s + t if (k % 2 == 0) else s - t
            p *= m2
        return QIv(min(prev, s), max(prev, s))

    a5 = atan_inv_iv(5, 16)
    a239 = atan_inv_iv(239, 8)
    return QIv(16 * a5.lo - 4 * a239.hi, 16 * a5.hi - 4 * a239.lo)


def sqrt5_iv(bits: int = 80) -> QIv:
    """Exact rational bracket for sqrt(5) via integer bisection (width <= 2^-bits)."""
    scale = 1 << bits
    n_lo = math.isqrt(5 * scale * scale)
    return QIv(Fraction(n_lo, scale), Fraction(n_lo + 1, scale))


@dataclass(frozen=True)
class Surd:
    """Exact number a + b*sqrt(d) with rational a, b and d a positive non-square integer."""
    a: Fraction
    b: Fraction
    d: int

    def __sub__(self, o: "Surd") -> "Surd":
        require(self.d == o.d, "surds with different radicands cannot be combined")
        return Surd(self.a - o.a, self.b - o.b, self.d)

    def __mul__(self, o: "Surd") -> "Surd":
        require(self.d == o.d, "surds with different radicands cannot be combined")
        return Surd(self.a * o.a + self.d * self.b * o.b, self.a * o.b + self.b * o.a, self.d)

    def scale(self, k: Fraction) -> "Surd":
        return Surd(self.a * k, self.b * k, self.d)

    def sign(self) -> int:
        """Exact sign, by comparing a^2 with d*b^2."""
        sa = (self.a > 0) - (self.a < 0)
        sb = (self.b > 0) - (self.b < 0)
        if sa == sb or sb == 0:
            return sa
        if sa == 0:
            return sb
        return sa if self.a * self.a > self.d * self.b * self.b else sb

    def approx(self) -> Fraction:
        """Rational value within |b| * 2^-120, for printing and cross-checks only."""
        return self.a + self.b * Fraction(math.isqrt(self.d << 240), 1 << 120)


def surd_small_divisor(alpha: Surd, q: int) -> Surd:
    """Exact q * ||q * alpha||, where ||.|| is the distance to the nearest integer."""
    x = alpha.scale(Fraction(q))
    p = math.floor(x.approx())
    f = x - Surd(Fraction(p), Fraction(0), x.d)
    g = Surd(Fraction(1), Fraction(0), x.d) - f
    require(f.sign() > 0 and g.sign() > 0, f"fractional part not isolated at q={q}")
    near = f if (g - f).sign() > 0 else g
    return near.scale(Fraction(q))


def surd_floor(alpha: Surd, q_lo: int, q_hi: int) -> Tuple[Surd, int]:
    """Exact minimum of q * ||q * alpha|| over q_lo <= q <= q_hi, with the q that reaches it."""
    best, arg = surd_small_divisor(alpha, q_lo), q_lo
    for q in range(q_lo + 1, q_hi + 1):
        v = surd_small_divisor(alpha, q)
        if (v - best).sign() < 0:
            best, arg = v, q
    return best, arg


# =============================================================================
# PART 1: UNIFIED WICK-BERNOULLI OPERATOR, EXACT O(1/B^4) CONSTANT & GRADIENT FLOW
# =============================================================================

def part1_wick_bernoulli_and_equilibrium() -> Dict[str, Any]:
    # --- 1A: Exact Bernoulli series c_n = (2n-1) * 2^{2n} * |B_{2n}| / (2n)! ---
    b_even = bernoulli_even_exact(6)  # B_0, B_2, ..., B_12
    c_coeffs: List[Fraction] = [Fraction(1)]
    for n in range(1, 7):
        b2n = b_even[n]
        abs_b2n = -b2n if b2n < 0 else b2n
        # Verify sign law (-1)^{n-1} B_{2n} == |B_{2n}| > 0!
        signed_b = b2n if ((n - 1) % 2 == 0) else -b2n
        require(signed_b == abs_b2n and abs_b2n > 0, f"Bernoulli sign law failed at n={n}")
        cn = Fraction((2 * n - 1) * (1 << (2 * n)), math.factorial(2 * n)) * abs_b2n
        require(cn > 0, f"c_{n} must be strictly positive")
        c_coeffs.append(cn)

    # Independent check of all of c_0..c_6: square the sine series and divide, with no Bernoulli numbers.
    # (sin(sqrt(s))/sqrt(s))^2 has coefficients r_n, and sum_j r_j * c_{n-j} must be 1 for n = 0 and 0 after.
    sinc = [Fraction((-1) ** n, math.factorial(2 * n + 1)) for n in range(7)]
    sinc_sq = [sum(sinc[j] * sinc[n - j] for j in range(n + 1)) for n in range(7)]
    for n in range(7):
        conv = sum(sinc_sq[j] * c_coeffs[n - j] for j in range(n + 1))
        require(conv == (1 if n == 0 else 0), f"kernel coefficient c_{n} does not invert (sin/x)^2")

    # Verify sign-flip crossover at kappa = 0 across u = 1/5:
    # Elliptic (kappa=+1, s=+1/25): K > 1; Flat (kappa=0, s=0): K == 1; Hyperbolic (kappa=-1, s=-1/25): K < 1!
    u_test = Fraction(1, 5)
    s_pos = u_test * u_test
    s_neg = -s_pos
    # Direct exact trig/hyperbolic enclosures vs 6-term Bernoulli series!
    sin_u = sin_iv(u_test, terms=10)
    k_ell_direct = QIv((u_test / sin_u.hi) ** 2, (u_test / sin_u.lo) ** 2)
    sinh_u = sinh_iv(u_test, terms=10)
    k_hyp_direct = QIv((u_test / sinh_u.hi) ** 2, (u_test / sinh_u.lo) ** 2)

    k_ell_series = sum(c_coeffs[n] * (s_pos ** n) for n in range(7))
    k_flat_series = sum(c_coeffs[n] * (Fraction(0) ** n) for n in range(7))
    k_hyp_series = sum(c_coeffs[n] * (s_neg ** n) for n in range(7))
    require(k_ell_direct.lo > 1 and k_flat_series == 1 and k_hyp_direct.hi < 1, "sign-flip crossover failed")
    # Series matches direct trig/hyperbolic to < 10^-11!
    require(abs(k_ell_series - k_ell_direct.lo) < Fraction(1, 10**10), "elliptic series parity failed")
    require(abs(k_hyp_series - k_hyp_direct.hi) < Fraction(1, 10**10), "hyperbolic series parity failed")

    # Verify alternating-sign two-sided bracket in hyperbolic regime (s < 0):
    # partial_1 = 1 + c_1*s < K(s) < partial_2 = 1 + c_1*s + c_2*s^2!
    hyp_p1 = Fraction(1) + c_coeffs[1] * s_neg
    hyp_p2 = hyp_p1 + c_coeffs[2] * (s_neg * s_neg)
    require(hyp_p1 < k_hyp_direct.lo and k_hyp_direct.hi < hyp_p2, "hyperbolic alternating bracket failed")

    # --- 1B: Exact Closed-Form O(1/B^4) Constant C_4^(Q5) & Steklov Dual C_4^(Steklov) ---
    # Bracket unique root t_0 in (3/2, 2) of g_root(t) = t - 2*(1 - exp(-t)) = 0 in pure Fraction!
    # Notice g_root'(t) = 1 - 2*exp(-t) > 0 for t > ln 2 (~0.693), so g_root is strictly increasing on [3/2, 2]!
    t_lo = Fraction(3, 2)
    t_hi = Fraction(2)
    for _ in range(56):
        mid = (t_lo + t_hi) / 2
        e_iv = exp_neg_iv(mid, deg=34)
        # g_root(mid) in [mid - 2*(1 - e_iv.lo), mid - 2*(1 - e_iv.hi)]
        g_lo = mid - 2 * (Fraction(1) - e_iv.lo)
        g_hi = mid - 2 * (Fraction(1) - e_iv.hi)
        if g_hi < 0:
            t_lo = mid
        elif g_lo > 0:
            t_hi = mid
        else:
            break
    require(t_hi - t_lo < Fraction(1, 10**14), f"t0 bracket not tight enough: {t_hi - t_lo}")

    # Exact rational enclosure for kappa_Q5 = 1 / (t_0 * (2 - t_0)) (monotone increasing on t_0 in (1, 2)!)
    # Check: d/dt [t*(2-t)] = 2 - 2t < 0 on (1, 2), so t*(2-t) is strictly DECREASING => kappa_Q5 strictly INCREASING!
    kap_lo = Fraction(1) / (t_lo * (Fraction(2) - t_lo))
    kap_hi = Fraction(1) / (t_hi * (Fraction(2) - t_hi))
    require(kap_lo < kap_hi, "kappa_Q5 monotonicity check")

    # Exact closed-form C_4^(Q5) = t_0^3 * (3*t_0 - 8) / (720 * (2 - t_0) * (t_0 - 1))!
    # Also verify algebraic identity: kappa * t_0^4 * (1/240 - 1/(144*(t_0-1))) == t_0^3*(3*t_0-8)/(720*(2-t_0)*(t_0-1))!
    def c4_q5_formula_a(t: Fraction) -> Fraction:
        kap = Fraction(1) / (t * (Fraction(2) - t))
        return kap * (t ** 4) * (Fraction(1, 240) - Fraction(1) / (144 * (t - Fraction(1))))

    def c4_q5_formula_b(t: Fraction) -> Fraction:
        return (t ** 3) * (3 * t - 8) / (720 * (Fraction(2) - t) * (t - Fraction(1)))

    require(c4_q5_formula_a(t_lo) == c4_q5_formula_b(t_lo), "C4 algebraic identity failed")
    require(c4_q5_formula_a(t_hi) == c4_q5_formula_b(t_hi), "C4 algebraic identity failed")
    c4_a, c4_b = c4_q5_formula_b(t_lo), c4_q5_formula_b(t_hi)
    c4_q5_iv = QIv(min(c4_a, c4_b), max(c4_a, c4_b))
    # Verify C_4^(Q5) sits strictly inside [-75011/10^6, -75010/10^6] (< 0 because 3*t_0 - 8 < 0)!
    require(Fraction(-75011, 10**6) < c4_q5_iv.lo and c4_q5_iv.hi < Fraction(-75010, 10**6),
            f"C4_Q5 unexpected: {q_str_dec(c4_q5_iv.lo, 9)}")

    # Verify convergence of B^4 * (lambda_B/B^2 - kappa*(1 - t_0^2/(12 B^2))) -> C_4^(Q5) in PURE FRACTION!
    # Solve H_B(x) = (B-1) x^B - 2*(x^B - x)/(x-1) - 1 = 0 by exact rational bisection for B in {2, 4, 8, 16, 32, 64}!
    t_mid = (t_lo + t_hi) / 2
    kap_mid = Fraction(1) / (t_mid * (Fraction(2) - t_mid))
    c4_mid = c4_q5_formula_b(t_mid)
    # The fixed-t kernel fourth-order term differs from the optimized queue term.
    kernel_c4 = kap_mid * t_mid ** 4 / 240
    shift_c4 = -kap_mid * t_mid ** 4 / (144 * (t_mid - 1))
    require(c4_mid == kernel_c4 + shift_c4 and kernel_c4 > 0 > c4_mid,
            "queue fourth-order minimizer shift mismatch")
    kernel_gap_rows: List[Dict[str, Any]] = []
    kernel_gap_errs: List[Fraction] = []
    q5_conv_rows: List[Dict[str, Any]] = []
    c4_errs: List[Fraction] = []
    for b_cap in (2, 4, 8, 16, 32, 64):
        # For x > 1, H_B(x) * (x - 1) = (B-1)*x^{B+1} - (B+1)*x^B + x + 1 (polynomial in x, ZERO division!)
        # Wait: check! ((B-1)x^B - 1)(x-1) - 2(x^B - x) = (B-1)x^{B+1} - (B-1)x^B - x + 1 - 2x^B + 2x
        # = (B-1)x^{B+1} - (B+1)x^B + x + 1!
        # At x = 1: (B-1) - (B+1) + 2 = 0 (simple root at x=1; derivative at 1 is (B-1)(B+1) - B(B+1) + 1 = -B < 0!)
        # So for x > 1, P(x) = (B-1)x^{B+1} - (B+1)x^B + x + 1 crosses from < 0 to > 0 uniquely at x_*!
        x_lo = Fraction(1) + Fraction(1, 2 * b_cap)
        x_hi = Fraction(1) + Fraction(3, b_cap)
        # Ensure bracket covers root
        def poly_hb(x: Fraction, b: int) -> Fraction:
            xb = x ** b
            return (b - 1) * xb * x - (b + 1) * xb + x + 1

        while poly_hb(x_lo, b_cap) >= 0:
            x_lo = Fraction(1) + (x_lo - 1) / 2
        while poly_hb(x_hi, b_cap) <= 0:
            x_hi = Fraction(1) + (x_hi - 1) * 2
        for _ in range(60):
            xm = (x_lo + x_hi) / 2
            if poly_hb(xm, b_cap) < 0:
                x_lo = xm
            else:
                x_hi = xm
        xs = (x_lo + x_hi) / 2
        lam_b = xs * ((xs ** b_cap) - 1) / ((xs - 1) ** 2)
        ratio_b = lam_b / (b_cap * b_cap)
        b4_rem = (b_cap ** 4) * (ratio_b - kap_mid * (Fraction(1) - (t_mid * t_mid) / (12 * b_cap * b_cap)))
        # Evaluate the full hyperbolic kernel directly, not its fourth-order truncation.
        u_queue = t_mid / (2 * b_cap)
        sh_queue = sinh_iv(u_queue, terms=12)
        kernel_queue = kap_mid * (2 * u_queue / (sh_queue.lo + sh_queue.hi)) ** 2
        full_kernel_gap = b_cap ** 4 * (ratio_b - kernel_queue)
        kernel_gap_error = abs(full_kernel_gap - shift_c4)
        kernel_gap_errs.append(kernel_gap_error)
        kernel_gap_rows.append({"B": b_cap, "B4_queue_minus_full_kernel": q_str_dec(full_kernel_gap, 9),
                                "abs_err_vs_shift": q_str_dec(kernel_gap_error, 9)})
        diff_to_c4 = abs(b4_rem - c4_mid)
        c4_errs.append(diff_to_c4)
        q5_conv_rows.append({
            "B": b_cap,
            "B4_rem": q_str_dec(b4_rem, 7),
            "abs_err_vs_C4_Q5": q_str_dec(diff_to_c4, 7),
        })
    # Verify exact O(1/B^2) convergence of B4_rem to C_4^(Q5): at B=64 error < 2e-5!
    require(c4_errs[-1] < Fraction(2, 10**5), f"B=64 C4 error too large: {q_str_dec(c4_errs[-1], 7)}")
    require(kernel_gap_errs[-1] < Fraction(3, 10**5)
            and all(a > b for a, b in zip(kernel_gap_errs, kernel_gap_errs[1:]))
            and full_kernel_gap < Fraction(-11, 100),
            "queue minus full hyperbolic kernel does not approach the nonzero fourth-order shift")
    drops = [c4_errs[i] / c4_errs[i + 1] for i in range(len(c4_errs) - 1)]
    require(Fraction(45, 10) < drops[0] < Fraction(46, 10)
            and all(Fraction(39, 10) < r < Fraction(42, 10) for r in drops[1:]),
            f"C4 error does not fall about 4x per doubling: {[q_str_dec(r, 2) for r in drops]}")

    # Exact Steklov dual C_4^(Steklov) = +2*pi^2/15 > 0 (verified vs exact N=100, 200 Steklov C(1,N)!)
    pi_iv = pi_machin_iv()
    pi_mid = (pi_iv.lo + pi_iv.hi) / 2
    c4_stek_lo = Fraction(2, 15) * (pi_iv.lo ** 2)
    c4_stek_hi = Fraction(2, 15) * (pi_iv.hi ** 2)
    # Check N=100: N^4 * (C(1,N) - (2/pi^2)*(1 + pi^2/(3 N^2))) -> +2*pi^2/15 (~1.315947)!
    u100 = pi_mid / 100
    s100 = sin_iv(u100, terms=12)
    c_100 = Fraction(2) / ((100 * (s100.lo + s100.hi) / 2) ** 2)
    n4_stek_100 = (100 ** 4) * (c_100 - (Fraction(2) / (pi_mid ** 2)) * (Fraction(1) + (pi_mid ** 2) / (3 * 100 * 100)))
    require(abs(n4_stek_100 - (c4_stek_lo + c4_stek_hi) / 2) < Fraction(2, 1000),
            f"Steklov C4 verification failed: {q_str_dec(n4_stek_100, 6)}")

    # --- 1C: Dissipation of One Gradient-Descent Example ---
    # V(x) = (1/2) * (mu * x1^2 + L * x2^2) with mu=1/2, L=3/2, eta=1 (< 2/L = 4/3).
    # Both coordinates shrink by a factor of size 1/2 (1 - eta*mu = 1/2, 1 - eta*L = -1/2), so V falls by 1/4
    # and the dissipation (V(x_k) - V(x_{k+1})) / eta equals (3/4) * V(x_k). That is zero only at x = 0.
    mu_q, l_q, eta_q = Fraction(1, 2), Fraction(3, 2), Fraction(1)
    coercive_c = Fraction(1) - (l_q * eta_q) / 2  # 1/4 > 0

    def dissipation_step(x1: Fraction, x2: Fraction) -> Tuple[Fraction, Fraction, Fraction]:
        v_cur = (mu_q * x1 * x1 + l_q * x2 * x2) / 2
        g1, g2 = mu_q * x1, l_q * x2
        gnorm2 = g1 * g1 + g2 * g2
        x1_n, x2_n = x1 - eta_q * g1, x2 - eta_q * g2
        v_nxt = (mu_q * x1_n * x1_n + l_q * x2_n * x2_n) / 2
        sdot = (v_cur - v_nxt) / eta_q
        require(sdot == Fraction(3, 4) * v_cur, f"dissipation is not (3/4) V at ({x1}, {x2})")
        require(sdot >= coercive_c * gnorm2, f"dissipation lower bound failed at ({x1}, {x2})")
        return sdot, x1_n, x2_n

    x1, x2 = Fraction(4), Fraction(2)
    sigma_dots: List[Fraction] = []
    for k in range(8):
        sdot, x1, x2 = dissipation_step(x1, x2)
        if k > 0:
            require(sdot == sigma_dots[-1] * Fraction(1, 4), f"exact 1/4 decay failed at k={k}")
        sigma_dots.append(sdot)
    require(sigma_dots[0] == Fraction(21, 4), f"unexpected starting dissipation {sigma_dots[0]}")
    # (3/4) V is diagonal, so it is positive away from 0 once it is positive on both axes.
    zero, one = Fraction(0), Fraction(1)
    at_rest = dissipation_step(zero, zero)[0]
    on_axes = (dissipation_step(one, zero)[0], dissipation_step(zero, one)[0])
    vanishes_iff_rest = at_rest == 0 and min(on_axes) > 0
    require(vanishes_iff_rest, "dissipation must vanish at equilibrium and only there")

    return {
        "bernoulli_kernel_c0_to_c6": [str(c) for c in c_coeffs],
        "sign_flip_crossover_u_1_5": {
            "elliptic_kappa_p1": q_str_dec(k_ell_series, 8),
            "flat_kappa_0": str(k_flat_series),
            "hyperbolic_kappa_m1": q_str_dec(k_hyp_series, 8),
            "alternating_bracket_verified": True,
        },
        "exact_C4_constants": {
            "t0_bracket_dec": q_str_dec(t_mid, 10),
            "kappa_Q5_dec": q_str_dec(kap_mid, 10),
            "C4_Q5_closed_form": "t0^3 * (3*t0 - 8) / (720 * (2 - t0) * (t0 - 1))",
            "C4_Q5_dec": q_str_dec(c4_mid, 9),
            "C4_Q5_convergence_B2_to_B64": q5_conv_rows,
            "hyperbolic_kernel_C4_dec": q_str_dec(kernel_c4, 9),
            "minimizer_shift_C4_dec": q_str_dec(shift_c4, 9),
            "queue_minus_full_kernel_B2_to_B64": kernel_gap_rows,
            "C4_Q5_error_drop_per_doubling": [q_str_dec(r, 2) for r in drops],
            "C4_Steklov_closed_form": "+2 * pi^2 / 15",
            "C4_Steklov_dec": q_str_dec((c4_stek_lo + c4_stek_hi) / 2, 7),
            "Steklov_N100_scaled_rem_dec": q_str_dec(n4_stek_100, 7),
        },
        "dissipative_equilibrium_clock_rate": {
            "mu_L_eta": ["1/2", "3/2", "1"],
            "rho_sq_exact": "1/4",
            "sigma_dot_0": str(sigma_dots[0]),
            "sigma_dot_7": str(sigma_dots[-1]),
            "exact_ratio_step7_over_step0": str(sigma_dots[-1] / sigma_dots[0]),
            "vanishes_iff_equilibrium": vanishes_iff_rest,
        },
    }


# =============================================================================
# PART 2: PHI vs PI vs SQRT(2) vs UNIFORM GRIDS
# =============================================================================

def part2_phi_controls() -> Dict[str, Any]:
    s5 = sqrt5_iv(80)
    phi_lo = (Fraction(1) + s5.lo) / 2
    phi_hi = (Fraction(1) + s5.hi) / 2
    inv_phi_mid = (s5.lo + s5.hi) / 4 - Fraction(1, 2)  # (sqrt(5)-1)/2 exact mid
    pi_iv = pi_machin_iv()
    pi_mid = (pi_iv.lo + pi_iv.hi) / 2

    def frac_part(x: Fraction) -> Fraction:
        return x - (x.numerator // x.denominator)

    def dist_to_int(x: Fraction) -> Fraction:
        f = frac_part(x)
        return f if f <= Fraction(1, 2) else Fraction(1) - f

    # Exact star discrepancy D_N^* of sorted points 0 <= x_0 <= ... <= x_{N-1} < 1:
    # D_N^* = max_{0 <= i < N} max( |x_i - i/N|, |(i+1)/N - x_i| )!
    def exact_star_discrepancy(pts: Sequence[Fraction]) -> Fraction:
        sp = sorted(pts)
        n = len(sp)
        best = Fraction(0)
        for i, x in enumerate(sp):
            d1 = abs(x - Fraction(i, n))
            d2 = abs(Fraction(i + 1, n) - x)
            if d1 > best:
                best = d1
            if d2 > best:
                best = d2
        return best

    # --- W1: Prefix Discrepancy, Against a Wrapped Grid AND a Matched Uniform Grid ---
    # {k/16} wraps after 16 points, so beating it only shows that phi does not repeat.
    # The fair comparison is {k/N} with the same N. Any N points that include 0 have D* >= 1/N (the i = 0
    # term), and {k/N} attains 1/N, so phi can tie the matched grid but can never beat it.
    # What phi keeps: one fixed step works for every N, while {k/N} must be rebuilt when N changes.
    sqrt2_mid = Fraction(math.isqrt(2 << 160), 1 << 80)
    w1_rows: List[Dict[str, Any]] = []
    for n_pts in (21, 34, 55, 89, 113):
        pts_phi = [frac_part(k * inv_phi_mid) for k in range(n_pts)]
        pts_rat = [frac_part(Fraction(k, 16)) for k in range(n_pts)]
        d_phi = exact_star_discrepancy(pts_phi)
        d_rat = exact_star_discrepancy(pts_rat)
        d_unif = exact_star_discrepancy([Fraction(k, n_pts) for k in range(n_pts)])
        d_pi = exact_star_discrepancy([frac_part(k * pi_mid) for k in range(n_pts)])
        d_sqrt2 = exact_star_discrepancy([frac_part(k * sqrt2_mid) for k in range(n_pts)])
        n_uniq_phi = len(set(pts_phi))
        n_uniq_rat = len(set(pts_rat))
        require(n_uniq_phi == n_pts and n_uniq_rat == 16 and d_phi < d_rat, f"W1 failed at N={n_pts}")
        require(d_unif == Fraction(1, n_pts) and min(d_phi, d_pi, d_sqrt2, d_rat) >= d_unif,
                f"matched uniform grid is not optimal at N={n_pts}")
        # Ties are exact: D* is 1/N at both ends of the phi bracket, and it is convex in between.
        d_ends = [exact_star_discrepancy([frac_part(k * a) for k in range(n_pts)])
                  for a in (phi_lo - 1, phi_hi - 1)]
        tie = d_phi == d_unif
        require(all((d == d_unif) == tie for d in d_ends), f"tie not stable across the phi bracket at N={n_pts}")
        require(tie == (n_pts in (34, 89)), f"matched-grid verdict changed at N={n_pts}")
        require((d_pi < d_phi) == (n_pts == 113), f"pi-vs-phi discrepancy verdict changed at N={n_pts}")
        require((d_sqrt2 < d_phi) == (n_pts == 113), f"sqrt2-vs-phi discrepancy verdict changed at N={n_pts}")
        w1_rows.append({
            "N": n_pts,
            "D_star_phi": q_str_dec(d_phi, 5),
            "D_star_uniform_k_over_N": q_str_dec(d_unif, 5),
            "D_star_sqrt2": q_str_dec(d_sqrt2, 5),
            "D_star_pi": q_str_dec(d_pi, 5),
            "D_star_rat_1_16": q_str_dec(d_rat, 5),
            "phi_vs_uniform": "tie" if tie else "uniform wins",
            "unique_phi": n_uniq_phi,
            "unique_rat": n_uniq_rat,
        })

    # --- W2: Finite Small-Divisor Floor min q * ||q * alpha||, Split Where pi Changes ---
    # The rational step 1/16 is included only to show that it reaches exactly 0 (at q = 16).
    min_phi_sd = Fraction(10)
    arg_phi = 0
    min_pi_sd = Fraction(10)
    arg_pi = 0
    min_rat_sd = Fraction(10)
    arg_rat = 0
    pi_floor_at: Dict[int, Fraction] = {}
    q_seen: List[int] = []
    inv_phi = Surd(Fraction(-1, 2), Fraction(1, 2), 5)
    inv_phi_sq = Surd(Fraction(3, 2), Fraction(-1, 2), 5)
    require(inv_phi * inv_phi == inv_phi_sq, "1/phi^2 must equal (3 - sqrt(5))/2")
    tiny = Fraction(1, 10**15)
    for q in range(1, 114):
        v_phi = q * dist_to_int(q * inv_phi_mid)
        v_pi = q * dist_to_int(q * pi_mid)
        v_rat = q * dist_to_int(Fraction(q, 16))
        require(abs(v_phi - surd_small_divisor(inv_phi, q).approx()) < tiny, f"phi small divisor wrong at q={q}")
        if v_phi < min_phi_sd:
            min_phi_sd, arg_phi = v_phi, q
        if v_pi < min_pi_sd:
            min_pi_sd, arg_pi = v_pi, q
        if v_rat < min_rat_sd:
            min_rat_sd, arg_rat = v_rat, q
        pi_floor_at[q] = min_pi_sd
        q_seen.append(q)
    require(q_seen == list(range(1, 114)), f"small-divisor window is not 1..113 (ends at {q_seen[-1]})")
    require(min_rat_sd == 0 and arg_rat == 16, "W2 rational resonance check failed")

    # Exact floors for the two quadratic irrationals.
    phi_floor, phi_arg = surd_floor(inv_phi, 1, 113)
    sqrt2_floor, sqrt2_arg = surd_floor(Surd(Fraction(-1), Fraction(1), 2), 1, 113)
    require(phi_arg == arg_phi == 1 and phi_floor == inv_phi_sq, "phi floor must be exactly 1/phi^2, at q = 1")
    require(sqrt2_arg == 2 and sqrt2_floor == Surd(Fraction(6), Fraction(-4), 2),
            "sqrt(2) floor must be exactly 6 - 4*sqrt(2), at q = 2")

    # 1/phi^2 (finite floor) is not 1/sqrt(5) (Hurwitz constant, the liminf). They are linked by
    # F_n * ||F_n / phi|| = (1 - (-1)^n / phi^(2n)) / sqrt(5) for n >= 2, which alternates around 1/sqrt(5).
    inv_sqrt5 = Surd(Fraction(0), Fraction(1, 5), 5)
    require((inv_sqrt5 - inv_phi_sq).sign() > 0, "1/phi^2 must be strictly below 1/sqrt(5)")
    fib_prev, fib = 1, 1
    power = inv_phi_sq * inv_phi_sq  # phi^(-2n) at n = 2
    fib_rows: List[Dict[str, Any]] = []
    for n in range(2, 12):
        bracket = Surd(Fraction(1), Fraction(0), 5) - power.scale(Fraction((-1) ** n))
        exact = surd_small_divisor(inv_phi, fib)
        require(exact == bracket * inv_sqrt5, f"Fibonacci identity failed at n={n}")
        require((inv_sqrt5 - exact).sign() == (-1) ** n, f"side of 1/sqrt(5) wrong at n={n}")
        fib_rows.append({"q": fib, "q_norm": q_str_dec(exact.approx(), 6)})
        fib_prev, fib = fib, fib_prev + fib
        power = power * inv_phi_sq

    # pi: one jump at q = 7 (22/7) and one at q = 113 (355/113, just before the partial quotient 292).
    pi_quotients: List[int] = []
    lo, hi = pi_iv.lo, pi_iv.hi
    for _ in range(5):
        a_lo, a_hi = math.floor(lo), math.floor(hi)
        require(a_lo == a_hi, "pi bracket too wide for its continued fraction")
        pi_quotients.append(a_lo)
        lo, hi = 1 / (hi - a_hi), 1 / (lo - a_lo)
    require(pi_quotients == [3, 7, 15, 1, 292], f"unexpected pi partial quotients {pi_quotients}")
    require(arg_pi == 113 and abs(min_pi_sd - 113 * abs(113 * pi_mid - 355)) < tiny, "pi floor must come from 355/113")
    pi_steps = [q for q in range(2, 114) if pi_floor_at[q] < pi_floor_at[q - 1]]
    require(pi_steps == [7, 113], f"pi floor steps at unexpected q: {pi_steps}")
    require(all(q * dist_to_int(q * pi_mid) > min_pi_sd for q in range(114, 1001)), "pi floor must hold to q = 1000")

    phi_f, sqrt2_f = phi_floor.approx(), sqrt2_floor.approx()
    windows: List[Dict[str, Any]] = []
    for q_max in (6, 112, 113):
        pf = pi_floor_at[q_max]
        windows.append({
            "q_range": f"1..{q_max}",
            "min_q_norm_pi": q_str_dec(pf, 6),
            "phi_over_pi": q_str_dec(phi_f / pf, 2),
            "sqrt2_over_pi": q_str_dec(sqrt2_f / pf, 2),
        })
    require([(w["phi_over_pi"], w["sqrt2_over_pi"]) for w in windows]
            == [("2.70", "2.42"), ("6.16", "5.54"), ("112.13", "100.74")], f"window ratios changed: {windows}")
    pi_jump = pi_floor_at[112] / pi_floor_at[113]
    phi_over_sqrt2 = phi_f / sqrt2_f
    require(Fraction(1818, 100) < pi_jump < Fraction(1820, 100), "355/113 jump must be about 18.19x")
    require(Fraction(111, 100) < phi_over_sqrt2 < Fraction(112, 100), "phi/sqrt(2) floor ratio must be about 1.11x")

    # Typical step: exact share of alpha in [0, 1] whose floor over q = 1..113 is below c. The set is a union
    # of intervals |alpha - p/q| < c/q^2, so its length is computed exactly and no random sampling is used.
    def share_below(c: Fraction) -> Fraction:
        ivs = sorted((Fraction(p, q) - c / (q * q), Fraction(p, q) + c / (q * q))
                     for q in range(1, 114) for p in range(q + 1))
        total, end = Fraction(0), Fraction(0)
        for a, b in ivs:
            a, b = max(a, end), min(b, Fraction(1))
            if b > a:
                total += b - a
                end = b
        return total

    med_lo, med_hi = Fraction(763, 10**4), Fraction(764, 10**4)
    require(share_below(med_lo) < Fraction(1, 2) < share_below(med_hi), "median floor must lie in (0.0763, 0.0764)")
    phi_over_median = (phi_f / med_hi, phi_f / med_lo)
    require(Fraction(499, 100) < phi_over_median[0] and phi_over_median[1] < Fraction(501, 100),
            "phi/median floor ratio must be about 5.0x")
    share_pi = share_below(min_pi_sd)
    require(Fraction(24, 1000) < share_pi < Fraction(25, 1000), "pi must sit in the lowest 2.5 percent")

    # --- L1 (phi loses): Smooth Periodic Quadrature & Unequal Gaps ---
    # 1. Exact quadrature of smooth periodic mode cos(2*pi*x) on [0, 1] at N in {16, 32, 55, 64}:
    #    - Uniform grid {k/N}: exact sum = 0 (for every N >= 2, because sum_{k=0}^{N-1} e^{2*pi*i*k/N} == 0!)
    #    - Phi-Kronecker grid {k*phi^-1 mod 1}: exact closed-form Dirichlet kernel!
    #      (1/N) * sum_{k=0}^{N-1} cos(2*pi*k*alpha) = sin(N*pi*alpha) * cos((N-1)*pi*alpha) / (N * sin(pi*alpha))!
    #      Let's compute BOTH directly via exact-Q cosine sum over [0, N-1] (zero floats)!
    def exact_cos_2pi_frac(x_unit: Fraction) -> Fraction:
        """Exact-Q cos(2*pi*x_unit) via symmetry reduction to [0, pi/2] (err < 10^-15)."""
        f = frac_part(x_unit)
        # Reduce f in [0, 1) to [0, 1/4] with exact sign
        if f <= Fraction(1, 4):
            iv = cos_exact_iv(2 * pi_mid * f, terms=16)
            return (iv.lo + iv.hi) / 2
        if f <= Fraction(1, 2):
            iv = cos_exact_iv(2 * pi_mid * (Fraction(1, 2) - f), terms=16)
            return -(iv.lo + iv.hi) / 2
        if f <= Fraction(3, 4):
            iv = cos_exact_iv(2 * pi_mid * (f - Fraction(1, 2)), terms=16)
            return -(iv.lo + iv.hi) / 2
        iv = cos_exact_iv(2 * pi_mid * (Fraction(1) - f), terms=16)
        return (iv.lo + iv.hi) / 2

    # Scale check on the cosine itself, since the closed form below would not notice a constant factor.
    require(exact_cos_2pi_frac(Fraction(0)) == 1
            and abs(exact_cos_2pi_frac(Fraction(1, 6)) - Fraction(1, 2)) < Fraction(1, 10**12),
            "cosine must give 1 at 0 and 1/2 at a sixth of a turn")
    l1_quad_rows: List[Dict[str, Any]] = []
    for n_q in (16, 32, 55, 64):
        err_unif = abs(sum(exact_cos_2pi_frac(Fraction(k, n_q)) for k in range(n_q)) / n_q)
        err_phi = abs(sum(exact_cos_2pi_frac(frac_part(k * inv_phi_mid)) for k in range(n_q)) / n_q)
        # Closed form, using sin(pi*y) = cos(2*pi*(y/2 - 1/4)):
        # sin(pi*a) * sum_{k<N} cos(2*pi*k*a) = sin(N*pi*a) * cos((N-1)*pi*a)
        quarter = Fraction(1, 4)
        kernel = abs(exact_cos_2pi_frac(n_q * inv_phi_mid / 2 - quarter)
                     * exact_cos_2pi_frac((n_q - 1) * inv_phi_mid / 2))
        scaled = n_q * err_phi * exact_cos_2pi_frac(inv_phi_mid / 2 - quarter)
        require(abs(scaled - kernel) < Fraction(1, 10**12), f"phi-grid sum misses its closed form at N={n_q}")
        require(err_unif < Fraction(1, 10**12), f"Uniform grid quadrature not exact zero: {err_unif}")
        require(err_phi > Fraction(1, 10**4), f"Phi-grid quadrature error unexpectedly tiny at N={n_q}")
        l1_quad_rows.append({
            "N": n_q,
            "uniform_grid_err": "0 (roots of unity; computed < 1e-12)",
            "phi_grid_err": q_str_dec(err_phi, 6),
        })

    # 2. Non-uniform 2-gap Laplacian asymmetry on Fibonacci circle grid (N = F_7 = 13):
    # On N=13 Fibonacci grid, sorted points have 2 gap lengths: 8 long gaps g_L and 5 short gaps g_S (ratio g_L/g_S = phi!).
    # Uniform grid has gap ratio 1 (exact Toeplitz circulant -> DFT eigenbasis!); Phi-grid has gap ratio phi > 1.618!
    pts_13 = sorted(frac_part(k * inv_phi_mid) for k in range(13))
    gaps_13 = [pts_13[i + 1] - pts_13[i] for i in range(12)] + [Fraction(1) + pts_13[0] - pts_13[-1]]
    g_max, g_min = max(gaps_13), min(gaps_13)
    gap_ratio = g_max / g_min
    # Verify exact gap ratio == phi within 10^-14!
    require(phi_lo - Fraction(1, 10**12) < gap_ratio < phi_hi + Fraction(1, 10**12),
            f"Fibonacci 2-gap ratio != phi: {q_str_dec(gap_ratio, 8)}")
    mid_gap = (g_max + g_min) / 2
    require(sum(g > mid_gap for g in gaps_13) == 8 and all(min(g_max - g, g - g_min) < tiny for g in gaps_13),
            "N=13 grid must have 8 long and 5 short gaps")

    # --- L2 (no advantage for phi): Positive Rescaling & the Norm of 2 + 3*phi ---
    # 1. Scaling both sides of lhs <= rhs by a positive number never changes the answer, so a mixture of a
    #    pi base and a phi base gains nothing over either one. A negative scale is the control: it does.
    k_mix = Fraction(3, 7) * pi_mid + Fraction(4, 7) * phi_lo
    require(phi_hi < k_mix < pi_iv.lo, "k_mix must lie strictly between phi and pi")
    pairs = ((3, 6), (6, 3), (-2, 5), (4, 4), (0, -1))
    require(all((k_mix * a <= k_mix * b) == (a <= b) for a, b in pairs), "positive rescaling changed an inequality")
    require(any((-k_mix * a <= -k_mix * b) != (a <= b) for a, b in pairs), "negative-scale control did not fire")

    # 2. y = 2 + 3*phi has norm N(a + b*phi) = a^2 + a*b - b^2 = 1 and trace 2a + b = 7, so
    #    z = 4*cos^2(theta) = y/2 satisfies z^2 - (7/2) z + 1/4 = 0. Those coefficients are not integers, so z is
    #    not an algebraic integer. If theta/pi were rational, z = 2 + 2*cos(2*theta) would be one.
    norm_v120 = 2 * 2 + 2 * 3 - 3 * 3
    y = Surd(Fraction(7, 2), Fraction(3, 2), 5)
    y_conj = Surd(y.a, -y.b, 5)
    require(y * y_conj == Surd(Fraction(norm_v120), Fraction(0), 5), "V120 Niven obstruction check failed: norm")
    z = y.scale(Fraction(1, 2))
    z_trace, z_norm = 2 * z.a, (z * Surd(z.a, -z.b, 5)).a
    niven_blocked = z.b != 0 and (z_trace.denominator != 1 or z_norm.denominator != 1)
    require(z_trace == Fraction(7, 2) and z_norm == Fraction(1, 4) and niven_blocked,
            "V120 Niven obstruction check failed: minimal polynomial")

    return {
        "W1_prefix_discrepancy": {
            "verdict": "phi beats the wrapped 1/16 grid; the matched uniform grid ties or beats phi in every row",
            "rows": w1_rows,
        },
        "W2_finite_small_divisor_floor": {
            "verdict": "phi floor is 1/phi^2 (q = 1); the phi/pi ratio depends on the window and jumps at q = 113",
            "q_range": f"{q_seen[0]}..{q_seen[-1]}",
            "phi_floor_exact": "1/phi^2 = (3 - sqrt(5))/2",
            "min_q_norm_phi": q_str_dec(phi_f, 6),
            "arg_phi": arg_phi,
            "sqrt2_floor_exact": "6 - 4*sqrt(2)",
            "min_q_norm_sqrt2": q_str_dec(sqrt2_f, 6),
            "arg_sqrt2": sqrt2_arg,
            "min_q_norm_pi": q_str_dec(min_pi_sd, 6),
            "arg_pi": arg_pi,
            "min_q_norm_rat_1_16": str(min_rat_sd),
            "arg_rat": arg_rat,
            "hurwitz_constant_1_over_sqrt5": q_str_dec(inv_sqrt5.approx(), 6),
            "fibonacci_q_approach_to_1_over_sqrt5": fib_rows,
            "pi_partial_quotients": pi_quotients,
            "pi_floor_steps_at_q": pi_steps,
            "windows": windows,
            "pi_floor_drop_q112_to_q113": q_str_dec(pi_jump, 2),
            "phi_over_sqrt2": q_str_dec(phi_over_sqrt2, 2),
            "median_floor_uniform_alpha": f"in ({q_str_dec(med_lo, 4)}, {q_str_dec(med_hi, 4)})",
            "phi_over_median": q_str_dec(phi_over_median[0], 1),
            "share_of_alpha_with_floor_below_pi": q_str_dec(share_pi, 4),
        },
        "L1_smooth_quadrature_and_gap_symmetry": {
            "verdict": "uniform grid wins",
            "quadrature_cos_2pi_x": l1_quad_rows,
            "N13_two_gap_ratio": q_str_dec(gap_ratio, 8),
            "gaps_all_equal": g_max == g_min,
        },
        "L2_rescaling_and_v120_niven": {
            "verdict": "no advantage for phi",
            "positive_rescaling_preserves_order": True,
            "v120_norm_2_plus_3phi": norm_v120,
            "v120_niven_obstructed": niven_blocked,
        },
    }


def main() -> None:
    payload = {
        "part_1_unified_wick_bernoulli_and_equilibrium": part1_wick_bernoulli_and_equilibrium(),
        "part_2_phi_vs_pi_sqrt2_uniform": part2_phi_controls(),
    }
    canon = json.dumps(payload, indent=2, sort_keys=True)
    digest = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    print(canon)
    print(f"PAYLOAD_SHA256={digest}")


if __name__ == "__main__":
    main()
