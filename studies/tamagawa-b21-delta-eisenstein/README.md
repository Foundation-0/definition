# Crystalline b21 Tamagawa Bridge, Bulka Delta Rigidity, Eisenstein-Wilson Trace, and Prefix-Shift Study

This study gives 105 standalone Lean 4.37.1 theorems (pure `Init`, zero Mathlib, zero `Std`) and an exact Python verifier across four connected results in arithmetic geometry and complexity theory. It extends the crystalline Hodge carrier study in PR #77 with zero overlapping files.

## Results

| Pillar | What is proved | Key Lean theorems |
| --- | --- | --- |
| 1. Crystalline `b21` and Tamagawa splitting | Hodge gauge preserves `b21`, trace, determinant, and `Sym^2` trace. Determinant coupling forces `b11 * a22 - a12 * b21 = 1 (mod p)`. Coarse `j` is blind modulo `p^2` at `j = 1728` (unique anomalous odd prime `p = 5`) and modulo `p^3` at `j = 0` (`p = 7, 19`). All 55 anomalous curves match `b21 = 0` with mod-`p^2` point splitting. | `CrysFrobW2.hodgeGauge_preserves_b21`, `CrysFrobW2.fil1_stable_iff_b21_zero`, `j1728_blind_mod_p2`, `j0_blind_mod_p3`, `unique_anomalous_j1728_prime`, `all55_anomalous_b21_matches_splitting`, `refute_naive_j_mod_p2_p5`, `refute_naive_j_mod_p3_p7`, `refute_naive_j_mod_p3_p19` |
| 2. Universal odd-power Tamagawa positivity | For every odd `p >= 3` and every `d >= 1`, the local Bloch-Kato factor `c_{p,p}(Sym^(2d-1) E)` is at most `1` whenever `p` is non-anomalous or `b21 != 0`. Strictly positive valuation holds if and only if `p` is anomalous, `b21 = 0`, and either `p = 3` with `3 <= d <= 7` or `p >= 5` with `d in {p, p + 1}`. Also proves the full `c_{p,p} = 1` classification and `176c2` witness. | `tamagawaExp_nonanomalous_le_zero`, `tamagawaExp_nonsplit_le_zero`, `tamagawaExp_pos_iff`, `rudd_cor64_nonsplit_eq_zero_iff`, `rudd_cor64_split_eq_zero_iff`, `tamagawa_jump_at_p`, `tamagawa_jump_at_p_succ`, `curve_176c2_exact_invariants` |
| 3. Bulka `A_p` Cayley-Wilson law and delta rigidity | At `g = 0`, the Borger Lambda-ring series `A_p` matches `n^(n-1)/n!` through degree `p`, giving `v_p(p^(p-1)/p!) = p - 2` for all `p >= 2`. Under `phi(z) = z^p - p^s z^k`, Bulka's canyon locks at `n = p^r` if and only if `s >= (p - 2)r + 2` (`p = 3`: `s = 3, 4`; `p = 5`: `s = 5, 8`). At resonance `g'(0) = 1 (mod p)`, Dwork integrality fails (`c = -1/4` at `p = 5` gives `v_5(A[5]) = -4`, `v_5(A[25]) = -28`). | `cayley_wilson_vp_at_p`, `delta_resonance_vp_neg`, `bulka_cayley_identity_p2`, `bulka_cayley_identity_p3`, `bulka_cayley_identity_p5`, `bulka_delta_rigidity_wall_p3`, `bulka_delta_rigidity_p5_k1_lo`, `bulka_delta_rigidity_p5_k1_hi`, `bulka_delta_rigidity_p5_k2_lo`, `bulka_delta_rigidity_p5_k2_hi`, `bulka_magic_lift_resonance_p5_n25` |
| 4. Teichmuller `R*S = p*I`, Eisenstein-Wilson trace, Nygaard SNF, and PM7 shift | Teichmuller lifts give `R*S = S*R = p*I (mod p^2)` across all 11 `(p, k)` pairs (`p in {5, 7, 11, 13, 17, 19}`). Balanced integer lifts shift every affine diagonal entry to `1 + W_p + 2*q_p(2) (mod p)`, independent of `k`, with cancellation at `p = 11`. Proves universal Nygaard `2 x 2` determinant `p^k(1 + p)` and the `2^(k-1)` deterministic prefix-shift obstruction. | `teich_diag_sum_mod_p2`, `lerch_fermat_pair_mod_p2`, `bal_diag_term_k_independent`, `radon_teichmuller_eisenstein_wilson_p5_p7_p11`, `radon_teichmuller_eisenstein_wilson_p13`, `radon_teichmuller_eisenstein_wilson_p17`, `radon_teichmuller_eisenstein_wilson_p19`, `eisenstein_wilson_cancel_p11`, `nygaard_syntomic_block_det`, `lexfirst_prefix_shift_exact`, `deterministic_heuristic_100pct_failure_on_lexfirst` |

## Files

- `TamagawaB21DeltaEisensteinCore.lean` (1,891 lines, 105 public pure-`Init` theorems).
- `check_axioms.lean` (108 lines, `#print axioms` check for every public theorem).
- `verify_tamagawa_b21_delta_eisenstein.py` (535 lines, stdlib `int` and `Fraction` verifier, zero floats, zero bare `assert` statements).
- `SHA256SUMS.txt` (cryptographic manifest for the study files).

## Verification

Run the Lean 4.37.1 compiler, fresh kernel checker, axiom audit, and three-mode Python verifier from this directory:

```bash
mkdir -p /tmp/tamagawa_olean
lean -DwarningAsError=true -M 2048 -j 1 \
  -o /tmp/tamagawa_olean/TamagawaB21DeltaEisensteinCore.olean \
  TamagawaB21DeltaEisensteinCore.lean
LEAN_PATH=/tmp/tamagawa_olean leanchecker --fresh TamagawaB21DeltaEisensteinCore
LEAN_PATH=/tmp/tamagawa_olean lean -DwarningAsError=true -M 2048 -j 1 check_axioms.lean
rm -rf /tmp/tamagawa_olean

python3 -I -B verify_tamagawa_b21_delta_eisenstein.py
python3 -I -O -B verify_tamagawa_b21_delta_eisenstein.py
python3 -I -B -W error verify_tamagawa_b21_delta_eisenstein.py
sha256sum -c SHA256SUMS.txt
```

## Audit Summary

| Check | Result |
| --- | --- |
| Lean `4.37.1` build | `-DwarningAsError=true` exit 0, `leanchecker --fresh` exit 0, zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`, zero `ofReduceBool` |
| Axioms (`105/105`) | 6 zero-axiom, 5 `[propext]`, 94 `[propext, Classical.choice, Quot.sound]`, 0 forbidden |
| Uncached axiom audit | 636 roots, 4,218 exact nodes, 4,338 hardened nodes (`--all --compare-lean-cache --fail-on-cache-bug`), `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0` |
| Python verifier | Byte-identical stdout across `-I -B`, `-I -O -B`, and `-I -B -W error` (SHA-256 `e09f817eb2ab17da928feae9599bd3325eb4d348bacbc66c53206d32bb1dd4b8`) |
