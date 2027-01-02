# Manin S_5 D=-2231, Prime S_4 D=-15199, B_71 Twin Separation, and CFI(G) mod_{tw<=2} Law

Standalone exact-arithmetic verification suite. Pure Python stdlib (`int` / `Fraction`), zero floats, zero raw `int/int` division, zero bare `assert`s. Three-mode byte-identical output (`-I -B`, `-I -O -B`, `-I -B -W error`).

Run:

```sh
python3 -I -B verify_manin_s5_b47_b71_cfi_general.py
```

Expected: `10/10 PASS`, `8/8 TRAPS FIRED`, verdict `PASS`.

## Verified Results

### Pillar 1: Independent Manin S_2(Gamma_0(59))^- Certification of D=-2231

- From-scratch Manin modular symbols (`dim M_2^- = 5`, `dim M_2^+ = 6`) reproduce the `T_2` charpoly `[-8, 16, 2, -9, 0, 1]` and confirm untwisted `L(f_59, 1) != 0` plus nonzero inert even controls (`D = -19, -20, -359, +5`).
- Exact Birch-Stevens winding vector `w_{-2231} = [0, 0, 0, 0, 0]` with EVEN root number `eps = +1` independently certifies genuine non-parity vanishing `L(f_59, chi_{-2231}, 1) = 0` (analytic rank `>= 10` on the 5-dimensional unsolvable `S_5` fivefold).
- Honest genus-factor scope note: `D = -23` (split mod 59) and `D = +97` (inert mod 59) BOTH have odd root number `eps = -1`, so their vanishing is parity-forced rather than exceptional. The product `-2231 = -23 * 97` restores even parity `eps = +1`, making the `D=-2231` vanishing genuinely non-parity.

### Pillar 2: 45k Congruence Sieve and B_71 Twin D_K=257 Separation

- Exact reduced-form `h(D)` sieve + 2D-ellipse `isqrt` Gross-lattice solver up to `|D| <= 45,000` finds 3 vanishing twists on `B_47` (187 inert `23|h(D)` candidates), led by PURE PRIME `D = -15199` (`h = 69 = 3*23`, `e = [18,36,36,12,36]`), double-certified in independent Manin `S_2(Gamma_0(47))^-` (`w_{-15199} = [0,0,0,0]`, `L(f_47, 1) != 0`, rank `>= 8` on `S_4` fourfold). Also `-32959` and `-35583`.
- On `B_59` (119 inert `29|h(D)` candidates, 44 prime), `-2231` and `-25271` vanish. Honest scope note: `0` prime inert fundamental discriminants `-q` with `|D| < 45,000` vanish on `B_59`.
- From-scratch `B_{71}` (`h=7`, `mass=35/12`, `B(71)=I_7`, twin `D_K=257` cubics `71a: x^3-5x+3` and `71b: x^3+x^2-4x-3`): census over `-1500 < D < 0` (219 inert) finds 5 twists orthogonal only to `71a` (`-1367, -1271, -739, -671, -119`) and 1 only to `71b` (`-287`), double-certified in Manin `S_2(Gamma_0(71))^-`.

### Pillar 3: General Non-Clique CFI(G) Zero-Counting (NOR, ;) Threshold Law

- Exact threshold `k*(G) == mod_{tw<=2}(G) = min{|S| : tw(G - S) <= 2}` certified across 7 base graphs: `K_{2,3}:0`, `K_4:1`, `K_{3,3}:1`, `Cube Q_3:2`, `K_5:2`, `Petersen:2`, `K_6:3`.
- Refutes naive `tw(G) - 2` via `Cube Q_3` (`tw=3` yet `k=1` blind: `24==24`) and refutes naive `fvs(G) - 1` via `K_{2,3}` (`fvs=2` yet `k=0` separates `9 vs 5`).
- Explicit short permutation-invariant pure `(NOR, ;)` witnesses separate `K_{3,3}` (`k=1`: `8 vs 0` on all 24 vertices), `Q_3` (`k=2`: `0 vs 4x12` antipodal), and `Petersen` (`k=2` non-adjacent: `24x8 vs 0`; adjacent `k=2` leaves a `K_4`-minor `tw=3` and ties `172==172`; dropping the `via_Q1` term collapses to `24==24`).
- Honest scope note: the `k*(G) == mod_{tw<=2}(G)` law is verified on a finite set of 7 graphs, not proven for all graphs.

## Files

- `verify_manin_s5_b47_b71_cfi_general.py`: standalone exact verifier (10 checks C01-C10, 8 adversarial traps T01-T08).
- `results.json`: canonical output from a passing run.
