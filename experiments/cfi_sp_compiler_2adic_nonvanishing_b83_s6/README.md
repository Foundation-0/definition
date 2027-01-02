# Universal CFI(G) mod_{tw<=2} Series-Parallel Compiler, Exact Eichler-Gross 2-Adic Non-Vanishing, B_59 Prime Census, and B_83 S_6 Sextic Tower

Verdict: PASS | Verifier: `verify_cfi_modtw2_compiler_b59_prime_b83_s6.py` (10/10 PASS, 9/9 TRAPS, pure stdlib `int`/`Fraction`, zero float literals, 3-mode byte-identical replay). Machine-readable results: `results.json`.

## Reproduce

```sh
python3 -I -B   experiments/cfi_sp_compiler_2adic_nonvanishing_b83_s6/verify_cfi_modtw2_compiler_b59_prime_b83_s6.py
python3 -I -O -B experiments/cfi_sp_compiler_2adic_nonvanishing_b83_s6/verify_cfi_modtw2_compiler_b59_prime_b83_s6.py
python3 -I -B -W error experiments/cfi_sp_compiler_2adic_nonvanishing_b83_s6/verify_cfi_modtw2_compiler_b59_prime_b83_s6.py
```

All three modes exit 0 with zero stderr and byte-identical stdout (SHA256 `bfe7e7bd032228d0c20c65571cbe185a6eb67232c49f4ffe2c456a9114b5633d`), reporting `10/10 PASS` and `9/9 TRAPS`.

## Verified Pillars

1. **CFI(G) Pinning Law: Bare `(NOR, ;)` Twin Refutation, Exact Repair, Boundary Stress-Tests, and 4-Rule SP Compiler (C01-C03, T01-T04)**:
   - **Critical Counterexample and Repair (C01, T01):** Compact `CFI(K_{2,4})` (24v, 8 false twins) and `CFI(K_{2,6})` (76v, 32 false twins) have `tw=2, mod_{tw<=2}=0` yet are bare-`(NOR, ;)`-blind at `k=0` (`5==5` identical atom tables; `k*=1 > 0` certified against all 24v), refuting unqualified bare `(NOR, ;)`. Repaired cleanly by `(NOR, ;, I)` (separates in round 1: `5 vs 4`) OR twin-free edge-subdivided `CFI(G)` where `I == ~(A;~A) & ~(~A;A)` is bare-`(NOR, ;)`-definable (`K_{2,4}` 40v separates at `k=0`: `26 vs 30`). Zero cardinality/diagonal leaks in the relational closure canonizer.
   - **Sharp Boundary Stress-Tests (C02, T02-T03):** Certified across 8 `tw<=2` graphs (`k=0`), `K_4 v K_4` (cut-vertex `v=0` separates all 32 matches while all 6 non-cut vertices fail), `K_4 + e + K_4` (2-orbit `k=1` fails on both bridge-end orbits and non-bridge; same-`K_4` `(0,1)` fails matching `(20,28)`; cross-`K_4` `(0,4)` separates all 240 pairs), equal-atom `W_4` (`13==13`) and `Prism` (`8==8`), `Octahedron K_{2,2,2}` (adjacent `(0,1)` separates; compact antipodal `(0,5)` ties at `209==209` due to twin collapse, cured by subdivision), `Wagner V_8`, and `Subdiv1_K4`/`SubdivAll_K4` (even pinning deg-2 subdivision vertex `v=4` separates).
   - **Explicit 4-Rule Series-Parallel `(NOR, ;)` Compiler (C03, T04):** Compiles pure `(NOR, COMP)` circuits (`LOOP`, `PAR` via `XNOR`, `ROOT`, `D1`, `D2`, recursive transpose `(X;Y)^T = Y^T;X^T`) directly from any `tw<=2` modulator `S` via `G - S`, certifying `17/17` valid graphs (`61..289` gates, `CFI^0 != 0` and `CFI^1 == 0`) and rejecting `3/3` `tw>=3` obstructions with exact `K_4`-minor cores.
2. **Exact Eichler-Gross Modulus, Unconditional `p == 1 (mod 8)` 2-Adic Prime Non-Vanishing, and `B_59` 350k Prime Census (C04-C05, T05-T06)**:
   - Proves `m_p = (p-1)/gcd(p-1,12) | h(D)` unconditionally for all inert fundamental `D < -4` with `e_D in Q*W` (verified on all 21 primes `11..97` and from-scratch `B_{23}`: `18/18` vanishing twists divisible by `11`, led by primes `-167, -271`).
   - **Unconditional 2-Adic Prime Obstruction:** `2 | m_p <=> p == 1 (mod 8)`, colliding with Gauss genus theory (`h(-q)` always odd for prime `D=-q`, `q == 3 mod 4`), so ZERO pure-prime inert fundamental twists `D = -q` can ever vanish on simple `J_0(p)` for `p == 1 (mod 8)` with Galois-irreducible `S_2(p)`. Independently certified on exact-Q Manin `S_2(41)^-` (`dim=3, m_{41}=10`): `0/63` primes vs `4/157` composites (`-776,-1124,-1284,-1495`, all `h=20`).
   - **Exhaustive `B_{59}` Prime Sieve (`3..350,000`):** Exact reduced-form census over all `7,530` inert primes confirms `7,530/7,530` odd `h(-q)` (`h == 29 mod 58` cuts the sieve `2x`), certifying `0/258` vanishing pure-prime twists below `350,000` (sharpest near-miss `D=-47911`, `h=145 = 5*29`, `L_1` deviation `8`, contrasting the exact composite hit `D=-2231` with `r=[24]*6`).
3. **From-Scratch `B_{83,inf}` Unsolvable `S_6` Sextic Hecke Tower and Manin `M_2(83)` Cross-Certification (C06-C09, T07-T09)**:
   - Exact `Q` construction (`p=83`, Ogg Monster prime, `h=8`, `units=[4,2,2,2,6,2,2,2]`, `mass=41/12`, `W_{83}` charpoly `(x-1)^7(x+1)`, `10/10` Brandt commutations) splits `S_2(83) = 83a1` (`y^2+xy+y=x^3+x^2+x`, `disc=-83`, `4/4` live `a_p`) plus irreducible sextic `83b` (`P_6 = [-8,-12,20,7,-9,-1,1]`).
   - Dedekind Frobenius witnesses `(6)` at `p=3`, `(1,5)` at `p=5`, `(1,1,1,1,2)` at `p=313` prove `Gal(K_{83b}/Q) == S_6` (completing the degree `1..6` Ogg tower); `p=2` maximal-order enlargement certifies index `8` from `disc(P_6)=579,816,704` to exact field discriminant `D_{K_{83b}} = 9,059,636 = 2^2 * 197 * 11497`.
   - Exact algebraic `Q`-Sturm (`Q_2(y=x^2)` `6/6` in `(0,8)`, `Q_3` `6/6` in `(0,12)`) certifies deg-12 Ihara-Bass RH (`R_{12}` exact functional equation); independent exact-Q Manin `M_2(83)^\pm` (`dim=7,8`) matches `T_2` identically, confirms untwisted `L(83a1,1)=0 != L(83b,1)`, Atkin-Lehner parity switch (`-7,-11,-23` vs `-8,-19,-24`), and bonus non-parity rank `>= 2` on `83a1` at split `D=-20`.

## Forward Unlock Horizon

- Extend the exact `h(-q) == 29 mod 58` `B_{59}` prime sieve beyond `1.5M` via fast quadratic-form class-group BSGS to locate or lower-bound the first pure-prime `S_5` rank `>= 10` twist.
- Lift the 4-rule series-parallel `(NOR, ;)` compiler from base-colored circuits to orbit-equivariant uncolored circuits on general twin-free `CFI(G)`.
