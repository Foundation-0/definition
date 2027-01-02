# B_101 S_7 Heptic Hecke Field, 2^k-Adic Redei Obstruction, and Compact-CFI Twin IFF

## Scope

This study packages a verified, pure-math, exact-arithmetic result set as a
standalone, reproducible verifier. Everything is computed from scratch in pure
Python stdlib (`int` / `Fraction` only): zero floats, zero bare `assert`
statements, zero external dependencies. The verifier prints a deterministic
report; `results.json` is the byte-identical captured stdout of a fresh run.

Scope statement: the claims certified here are exactly the checks enumerated in
`results.json` (10/10 PASS checks, 9/9 fired negative traps). Nothing outside
those checks is claimed.

## Files

- `verify_b101_s7_heptic_b83_rank12_2kadic_redei_cfi_twins.py` - the verifier.
- `results.json` - captured stdout of a fresh 3-mode replay (see below).
- `README.md` - this file.

## Reproduction

```sh
python3 -I -B verify_b101_s7_heptic_b83_rank12_2kadic_redei_cfi_twins.py > m1.json
python3 -I -O -B verify_b101_s7_heptic_b83_rank12_2kadic_redei_cfi_twins.py > m2.json
python3 -I -B -W error verify_b101_s7_heptic_b83_rank12_2kadic_redei_cfi_twins.py > m3.json
sha256sum m1.json m2.json m3.json
```

All three modes exit 0 with empty stderr and byte-identical output:

```
f63b5d39bd5c3edcc5dfc0c2f3a30f3caa7e8f5f07808c138d3452bc32b92322
```

## Certified pillars

### Pillar 1A: First unsolvable S_7 heptic Hecke field from B_{101,inf}

From-scratch construction of the maximal order of `B_{101,inf} = (-2, -101 / Q)`
(`det = 1/8`, `h = 9`, `mass = 25/6`, `W_{101}` characteristic polynomial
`(x-1)^8 (x+1)`) splits the weight-2 newspace `S_2(101) = 101a1 + 101b`.
Dedekind Frobenius certification proves the Hecke field of `101b`, defined by
`P_7 = [14, -43, -16, 47, 2, -13, 0, 1]`, has Galois group exactly `S_7`
(order 5040, unsolvable) via Frobenius primes 29 (7-cycle), 17, 5, and 883
(transposition). Exact `p = 2` maximal-order enlargement gives index 64 and
field discriminant `D_K = 1,124,401,088 = 2^6 * 17,568,767` with 0/127
remaining 2-integral masks. An algebraic Q-Sturm degree-14 Ihara-Bass RH check
and an independent Manin `M_2(101)^+-` cross-check (including a bonus split
`D = -24` rank `>= 2` on `101a1`) complete the picture. This extends the
unbroken `C_1 -> C_2 -> S_3 -> S_4 -> S_5 -> S_6 -> S_7` Hecke Galois tower
across `{11, 23, 41, 47, 59, 83, 101}`.

### Pillar 1B: B_83 (S_6, m_83 = 41) exhaustive twist sieve

Exhaustive sieve of `B_{83}` inert candidates below 100,000 (199 exact
`41 | h(D)` candidates) plus 54 positive split twists below 400 in Manin
`M_2(83)^+` certifies 0 vanishing twists on `83b`. Closest near-miss:
`D = -25959`, `h = 164`, `l1_dev = 8`.

### Pillar 2: General 2^k-adic Redei-Eichler class-group obstruction

The theorem `v_2(m_p) = v_2(p-1) - 2` is verified across all 20 primes
`p == 1 (mod 4)` up to 193, forcing `v_2(h(D)) >= v_2(p-1) - 2` on every inert
vanishing twist. Exact Manin `S_2(17)^-` (`m_17 = 4`) verification across
`(-1500, 0)` confirms 100% Redei Legendre equivalence and a sharp cliff:
0/63 one-prime and 0/57 two-prime Redei-0 discriminants vanish, versus 24/46
Redei-1 and 17/45 three-or-more-prime, with 41/41 divisible by 4, contrasting
the odd `m_101 = 25` case.

### Pillar 3: Exact compact-CFI twin-collapse IFF

Exact characterization (11/11 certified): compact `CFI^0(G)` has false twins
iff `G` has non-adjacent base false twins whose common neighbors all have
degree 2. Even `K_{2,4}` and `K_{2,6}` are bare-blind (`5 == 5`) while `C_4`
and odd `K_{2,3}`, `K_{2,5}` separate, and `K_{2,4} + (0,1)` is cured. The
exact `k*(bare)` vs `k*(I) = mod_{tw <= 2}` boundary suite includes the
Octahedron antipodal `209 == 209` case; connectedness is necessary
(disconnected `K_4 + K_4` has `mod = 2` yet `k* = 1`); and the exact
correction `fvs(K_{2,3}) == 1` is certified alongside 2-connected
`Triforce_2tree` and `Dumbbell` (`fvs = 2`, `tw = 2`, `k* = 0`).
