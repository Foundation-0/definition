# Operator Convergence and Rotated Contraction (Dec 31 Families)

This study records exact identities between the finite operators of `Foundation-0/definition` and four Dec 31 preprint families (388-391), mirrored from the upstream `openai/math` repository at commit `a2bbc6fd`.

Selected finite instances and arithmetic identities are replayed in pure `int`/`Fraction` arithmetic by `verify_operator_convergence.py`: 82,311 exact checks, 80,971 legacy-tagged checks (including identities and tautologies), 0 failures, byte-identical stdout across three interpreter modes.

## 1. Wick-Bernoulli Factorization of the Viscous Shear Threshold

The single-pass threshold for $R=U^{-1}DU$ with $U=I+sE_{12}$ factors identically through the Steklov/Wick-Bernoulli kernel of PR #22, $K(-1;u) = u^2/\sinh^2 u$:

$$s_{\mathrm{crit}}(\nu)^2 = \frac{4\lambda_1\lambda_2}{(\lambda_2-\lambda_1)^2} \cdot \frac{K\!\left(-1;\, \frac{\nu(\lambda_2-\lambda_1)}{2}\right)}{\sqrt{K(-1;\, \nu\lambda_1)\, K(-1;\, \nu\lambda_2)}}$$

Wick rotation $\nu \mapsto i\omega$ collapses $s_{\mathrm{crit}} \to 0$, because any nonzero shear amplifies distinct unit-circle phases. The factorization is exact hyperbolic-Bernoulli algebra and carries no PDE claim on its own.

## 2. Pythagorean $\mathrm{SO}(2,\mathbb{Q})$ Witness, Bandpass Dwell Paradox, Sylvester Certificate

At $(r,t,s) = (13/15,\, 5/12,\, 4/3)$ the shear-conjugated damping $R = U^{-1}DU$ has the exact rational singular vector $(16,13)$ with $R^\top R\,(16,13) = \frac{169}{144}(16,13)$, and the Pythagorean rotation $Q = \frac{1}{85}\left(\begin{smallmatrix}77 & -36 \\ 36 & 77\end{smallmatrix}\right) \in \mathrm{SO}(2,\mathbb{Q})$ hits the exact eigenvalue $13/12 = \|R\|_2$ on $(16,13)$.

The two-pass frame-dwell $M_k = (U^{-1}D^kU)\,D^k$ at $v = 99/100$, $r = v^9$, $t = v$, $s = 4/3$ is Sylvester-safe on $k \in \{1,2,3\}$, expansive on $k \in [4,17]$, and safe again for $k \ge 18$.

This sharpens `shortest_stay` (`Examples.lean:191`) and closes the spectral-radius blindness of PR #41: frame-switched contractivity over all $Q \in \mathrm{SO}(d)$ is decided over $\mathbb{Q}$ by Sylvester positivity $I - M^\top M \succ 0$, with zero floats and zero square roots.

## 3. Place-Lattice Hom-Duality and Rim-Milnor Gluing

For a finite-length DVR torsion cokernel $T = \bigoplus_i O/\varpi^{e_i}$, `truncatedIndex(n)` $= \sum_i \min(e_i, n) = \operatorname{len}\operatorname{Hom}_O(T, O_n)$. The saturation depth $n_{\mathrm{sat}} = e_d$ matches Curve XXV's bounded-torsion exponent and Curve XI's depth $w - e_d$, and `truncatedIndex(k)` separates the Smith splits $(0,2k)$ from $(k,k)$ at identical determinant valuation $2k$.

The profinite falsifier $B = (\mathbb{Z}_p e_0 \oplus \prod_{k \ge 1} \mathbb{Z}/p^k)/\mathbb{Z}_p(p e_0 - x)$ lifts to every finite level yet satisfies $\operatorname{Hom}_{\mathbb{Z}_p}^{\mathrm{cts}}(B, \mathbb{Z}_p) = 0$, so all-level finite lifting does not force an integral lift. Rim-Milnor gluing on $\mathbb{Z}[C_{p^a}]$ preserves the total area $\sum e_i = (r-1)a$ while inflating $e_{\max}$ by $a-1$.

## 4. Finite subdivision and proposed computability comparison

Module 6 checks three finite Kraft codebooks for antitone subdivision and exact mass conservation; it also checks finite scratch-map fixtures and arithmetic on defined bracket widths. It does not certify an infinite halting probability, a continuum system, or a clean-scratch implementation.

The atlas sketches the classical fact that the supremum of an increasing computable bounded rational sequence is left-c.e. and the converse at the sequence level. Applying this to the repository's abstract structures requires a computable presentation and realization theorem, and comparisons with the preprint probability hierarchy are not verified here.

## 5. Honest Scope and `NO_FORCED_LINK` Demarcation

The machine-checked part consists of finite-operator arithmetic over $\mathbb{Q}$ or $\mathbb{Z}$. Nothing in this study claims PDE blowup, GR cosmic censorship, Langlands fullness, or progress on the open conjectures of `Foundation-0/definition`.

Each cross-family bridge carries an explicit `NO_FORCED_LINK` marker where the finite identity stops, and the legacy-tagged category mixes positive identities, tautologies and negative examples; it is not a negative-control or mutation count.

## Files

| File | Content |
|---|---|
| `OPERATOR_CONVERGENCE_ATLAS.md` | master convergence matrix, finite checks and a separate classical argument sketch |
| `RECURSIVE_WHY_PEEL_CONVERGENCE.md` | four-stage false-bedrock sieve across three peels |
| `verify_operator_convergence.py` | exact `int`/`Fraction` verification oracle, standard library only |
| `SHA256SUMS.txt` | checksums of all staged files |

## Reproduction

```
python3 -I -B verify_operator_convergence.py
sha256sum -c SHA256SUMS.txt
```

The script prints `TOTAL_CHECKS=82311 TAGGED_CHECKS=80971 FAILURES=0` followed by payload SHA-256 `d175932a85a8958cad8f7c25effdb80590b8a364c9f9dac5a6f9be808b380f6d`. Full stdout SHA-256 is `08440f517f192efd40d26beff1f0647964768d558188e16d65c0d4aabe1f4c94`. Stdout is byte-identical under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, with empty stderr and no bytecode caches written.
