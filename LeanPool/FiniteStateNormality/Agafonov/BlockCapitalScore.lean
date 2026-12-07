/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.BlockLawGambler
public import LeanPool.FiniteStateNormality.Agafonov.RationalLogScore

/-!
# Exact aligned-block log score

The sum of block log likelihood ratios is exactly the empirical block law's
base-two log score, with the natural-log conversion and block count explicit.
-/

@[expose] public section


namespace Agafonov
open scoped BigOperators
noncomputable section

variable {b k : ℕ}

open Classical in
/-- The empirical log score written directly in terms of aligned word counts. -/
theorem empiricalBlockLaw_logScore (x : ℕ → Fin b) (α : LetterDistribution b)
    (β : LetterDistribution (Fintype.card (Fin k → Fin b))) (n : ℕ) :
    (empiricalBlockLaw x k n).logScore β (α.blockLaw k) =
      (∑ w : Fin k → Fin b,
        ((stepBlockCount x (List.ofFn w) k 0 (n + 1) : ℝ) / (n + 1)) *
          Real.log (β.blockPrefixMass (List.ofFn w) / α.wordMass (List.ofFn w))) /
        Real.log 2 := by
  unfold LetterDistribution.logScore
  congr 1
  simpa only [empiricalBlockLaw, LetterDistribution.blockLaw,
    LetterDistribution.blockPrefixMass_ofFn, Equiv.symm_apply_apply] using
    (blockWordEquiv b k).sum_comp (fun w =>
      ((stepBlockCount x (List.ofFn w) k 0 (n + 1) : ℝ) / (n + 1)) *
        Real.log (β.blockPrefixMass (List.ofFn w) / α.wordMass (List.ofFn w)))

open Classical in
/-- Exact conversion between an aligned-block log sum and its empirical score.
The identity is purely arithmetic and does not require full support. -/
theorem alignedBlock_log_sum_eq_score (x : ℕ → Fin b) (α : LetterDistribution b)
    (β : LetterDistribution (Fintype.card (Fin k → Fin b))) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1),
      Real.log (β.blockPrefixMass (prefixList (fun j => x (i * k + j)) k) /
        α.wordMass (prefixList (fun j => x (i * k + j)) k))) =
      (n + 1 : ℝ) * Real.log 2 * (empiricalBlockLaw x k n).logScore β (α.blockLaw k) := by
  have hsum := sampledWindowSum_eq_counts x k 0 k (n + 1)
    (fun w => Real.log (β.blockPrefixMass w / α.wordMass w))
  simp only [Nat.zero_add] at hsum
  rw [hsum, empiricalBlockLaw_logScore]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hl : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp

open Classical in
/-- The capital of the genuine finite-state block gambler has the exact empirical
log score at each positive aligned-block prefix. -/
theorem blockLawGambler_log_capital (α : LetterDistribution b) (hα : α.FullSupport)
    (hk : 0 < k) (β : LetterDistribution (Fintype.card (Fin k → Fin b)))
    (hβ : β.FullSupport) (x : ℕ → Fin b) (n : ℕ) :
    Real.log ((blockLawGambler α hα hk β hβ).capital (blockPrefixStart hk)
      (prefixList x ((n + 1) * k))) =
      (n + 1 : ℝ) * Real.log 2 * (empiricalBlockLaw x k n).logScore β (α.blockLaw k) := by
  rw [blockLawGambler_capital_product]
  rw [Real.log_prod (fun i _ => div_ne_zero
    (ne_of_gt (β.blockPrefixMass_pos hβ α.alphabet_pos _ (by simp)))
    (ne_of_gt (α.wordMass_pos hα _)))]
  exact alignedBlock_log_sum_eq_score x α β n

open Classical in
/-- Normalized capital growth in bits per input symbol is the block score
in bits per block divided by the block length. -/
theorem blockLawGambler_log_capital_rate (α : LetterDistribution b) (hα : α.FullSupport)
    (hk : 0 < k) (β : LetterDistribution (Fintype.card (Fin k → Fin b)))
    (hβ : β.FullSupport) (x : ℕ → Fin b) (n : ℕ) :
    Real.log ((blockLawGambler α hα hk β hβ).capital (blockPrefixStart hk)
      (prefixList x ((n + 1) * k))) / (((n + 1) * k : ℕ) * Real.log 2) =
      (empiricalBlockLaw x k n).logScore β (α.blockLaw k) / (k : ℝ) := by
  rw [blockLawGambler_log_capital]
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hk' : (k : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hk)
  have hl : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  push_cast
  field_simp

open Classical in
/-- Exact log value for the existing alpha-s-gale, retaining its reference-law
correction term rather than identifying gale value with raw capital. -/
theorem blockLawGambler_log_galeValue (α : LetterDistribution b) (hα : α.FullSupport)
    (hk : 0 < k) (β : LetterDistribution (Fintype.card (Fin k → Fin b)))
    (hβ : β.FullSupport) (x : ℕ → Fin b) (s : ℝ) (n : ℕ) :
    Real.log ((blockLawGambler α hα hk β hβ).galeValue s (blockPrefixStart hk)
      (prefixList x ((n + 1) * k))) =
      (1 - s) * Real.log (α.wordMass (prefixList x ((n + 1) * k))) +
        (n + 1 : ℝ) * Real.log 2 * (empiricalBlockLaw x k n).logScore β (α.blockLaw k) := by
  rw [WeightedGambler.galeValue,
    Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos (α.wordMass_pos hα _) _))
      (ne_of_gt ((blockLawGambler α hα hk β hβ).capital_pos
        (blockLawGambler_positive α hα hk β hβ) _ _)),
    Real.log_rpow (α.wordMass_pos hα _), blockLawGambler_log_capital]

end
end Agafonov
