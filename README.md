# Tight Universal Upper Bounds for All Strong Uniquely Solvable Puzzles via the F_2^2 Group Algebra

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25396350.svg)](https://doi.org/10.5281/zenodo.25396350)

This repository contains the compiled preprint (`paper/main.pdf`, source in `paper/main.tex`), the standalone Python verification suite (`scripts/verify_strong_usp_bounds.py`), and the single-file Lean 4 formalization (`lean/Post2026PnP/StrongUSPCapacityBound.lean`) proving sharp universal upper bounds for all Strong Uniquely Solvable Puzzles (tight and non-tight) and characterizing non-tight block-tensor obstructions.

Author: Arseniy Varlamov (Central University, `arceniyvarlamov@gmail.com`)
Zenodo DOI (latest version): https://doi.org/10.5281/zenodo.25396350 (v1.0.1: https://doi.org/10.5281/zenodo.25396351)

## Summary of Verified Results

1. Sharp universal bound for all Strong USPs (`StrongUSPCapacityBound.strong_usp_factorial_bound`, `strong_usp_card_lt_exp_three_halves`, `cksu_omega_ge_ten_log3_two_sub_four`). Every Strong USP `U` in `{1, 2, 3}^k` (tight or non-tight, for all `k >= 1`) satisfies `(|U|!)^{1/(|U|k)} <= (3/2)^{4/3}` and `|U| < e * (3/2)^{4k/3}`, yielding `C_SUSP <= (3/2)^{4/3} = 1.717071...` and `omega_CKSU >= 10 log_3(2) - 4 = 2.309297...` (unique integer minimum at `m = 4`), proved via CKSU permutation-lifting, `T_{(F_2^2)^{3sk}} = W_3^{otimes 6sk}`, a self-contained Behrend 1946 3-AP-free coordinate restriction, and Tao's Diagonal Lemma.
2. Unique global optimality of `(F_2^2, 2)` across all infinitely many finite abelian groups `G` (`|G| >= 3`) and all prime characteristics (Theorem 2 in `paper/main.pdf`, corroborated across all 180 pairs with `3 <= |G| <= 64` in `scripts/verify_strong_usp_bounds.py`).
3. Characteristic-2 Hyperdeterminant Slice-Rank Criterion (`char2_hdet1_ne_zero_implies_sliceRank_eq`, `strong_usp_support_tensor_char2_sliceRank_eq`). Proves `sr_F(M(U)) = |U|` for every Strong USP support tensor `M(U)` in characteristic `2` (and characteristic `0` via discrete valuation specialization).
4. Refutation of block-tensor slice-rank supermultiplicativity and exact border-subrank collapse (`T6_sliceRank_le_five`, `block_tensor_B3q2_sliceRank_refutation`, `twisted_B3q2_hdet1_eq_zero`, `Mnt3_non_tight`). Explicit integer tensors `T_6` (`sr <= 5 < 6`) and `B_{3q^2}` (`sr <= 2q^2 + q ceil(q/2) < 3q^2` for all `q >= 2`) over the minimal non-tight support `M_{nt3}` refute block-tensor slice-rank supermultiplicativity and universal `Aut(MM_{<q>})`-twisted `Hdet_1` nonvanishing. In addition, the elliptic invariant `j = 13997521/225` proves `Q_border(M_{nt3}) = 2 < 3`.

## Repository Layout

- `paper/main.pdf`, `paper/main.tex`: 16-page compiled preprint and LaTeX source.
- `scripts/verify_strong_usp_bounds.py`: standalone Python verifier (`python3 -W error`, runtime < 5s).
- `lean/Post2026PnP/StrongUSPCapacityBound.lean`: single-file Lean 4.33.1 + Mathlib formalization (1,796 lines, 45 public theorems and lemmas, zero `sorry`, zero warnings, zero `maxHeartbeats`).
- `lean/VerifyAxioms.lean`: prints exact axiom dependencies of all 17 headline theorems.
- `scripts/verify.sh`: end-to-end verification script running Python, keyword audit, `lake build`, and axiom check.
- `submission/ECCC_SUBMISSION.md`: ECCC submission metadata.

## Reproducing Verification

```bash
cd lean
lake exe cache get
cd ..
bash scripts/verify.sh
```

## License

MIT License. See `LICENSE`.
