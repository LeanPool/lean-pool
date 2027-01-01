/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WeylLaw.RefinementScale

/-!
# Removing the finite-cutoff assumption

At fixed box size and threshold, an integer cube large enough to contain
both native and continuum low modes exists. The cutoff is used only in the
proof and does not alter the native action or its spectrum.
-/

@[expose] public section

namespace WeylC19

open Filter
noncomputable section

/-- One integer cutoff satisfies both uniform low-mode support bounds. -/
theorem exists_common_low_mode_cutoff (boxLength threshold : ℝ)
    (hbox : 0 < boxLength) :
    ∃ cutoff : ℕ,
      boxLength ^ 2 * threshold < 32 * (cutoff : ℝ) ^ 2 ∧
      threshold <
        12 * (2 * Real.pi / boxLength) ^ 2 * (cutoff : ℝ) ^ 2 := by
  let q : ℝ := 12 * (2 * Real.pi / boxLength) ^ 2
  have hq : 0 < q := by
    dsimp [q]
    positivity
  obtain ⟨cutoff, hcutoff⟩ := exists_nat_gt
    (max 1 (max (boxLength ^ 2 * threshold / 32) (threshold / q)))
  have hone : (1 : ℝ) < cutoff :=
    (le_max_left (1 : ℝ) _).trans_lt hcutoff
  have hnative : boxLength ^ 2 * threshold / 32 < (cutoff : ℝ) :=
    ((le_max_left _ _).trans (le_max_right (1 : ℝ) _)).trans_lt hcutoff
  have hcontinuum : threshold / q < (cutoff : ℝ) :=
    ((le_max_right _ _).trans (le_max_right (1 : ℝ) _)).trans_lt hcutoff
  have hsquare : (cutoff : ℝ) ≤ (cutoff : ℝ) ^ 2 := by
    nlinarith
  refine ⟨cutoff, ?_, ?_⟩
  · have hlinear := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 32)).mp hnative
    nlinarith
  · have hlinear := (div_lt_iff₀ hq).mp hcontinuum
    change threshold < q * (cutoff : ℝ) ^ 2
    nlinarith [mul_le_mul_of_nonneg_left hsquare hq.le]

/-- At every fixed threshold outside the continuum box spectrum, the full
native C19 count eventually equals the full continuum integer-box count.
Neither side of the count is truncated by the proof's auxiliary cutoff. -/
theorem fixed_threshold_count_eventually
    (boxLength threshold : ℝ) (site : LeanDirac.InfiniteCubicSite)
    (hbox : 0 < boxLength)
    (havoids : ∀ integerLabel : Fin 3 → ℤ,
      integerBoxStiffness boxLength integerLabel ≠ threshold) :
    ∀ᶠ L : ℕ in atTop, ∀ hnonzero : L ≠ 0,
      @finiteSpectralCount L ⟨hnonzero⟩
        ((boxLength / L) ^ 2 * threshold) =
        continuumSpectralCount boxLength threshold := by
  obtain ⟨cutoff, hnative, hcontinuum⟩ :=
    exists_common_low_mode_cutoff boxLength threshold hbox
  exact fixed_threshold_count_eventually_of_cutoff boxLength threshold
    cutoff site hbox hnative hcontinuum (fun label _ => havoids label)

end
end WeylC19
