/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WeylLaw.QuadraticBallCount

/-!
# Off-spectrum thresholds for the ordered C19 Weyl limit

Every continuum comparison energy is the action-derived positive quadratic
coefficient times an integer sum of three squares. A half-integer squared
radius therefore avoids the entire spectrum, so the fixed-threshold native
count theorem applies without assuming away any modes.
-/

@[expose] public section

namespace WeylC19

open Filter
noncomputable section

/-- The midpoint between integer squared radii cannot be a three-square
integer eigenvalue. The coefficient is inherited from the C19 symbol. -/
theorem half_integer_radius_avoids (boxLength : ℝ)
    (hbox : 0 < boxLength) (N : ℕ) :
    ∀ label : Fin 3 → ℤ,
      integerBoxStiffness boxLength label ≠
        (12 * (2 * Real.pi / boxLength) ^ 2) *
          ((N : ℝ) ^ 2 + 1 / 2) := by
  intro label heq
  have hq : 0 < 12 * (2 * Real.pi / boxLength) ^ 2 := by positivity
  unfold integerBoxStiffness at heq
  have hsum :
      (((label 0 : ℤ) : ℝ) ^ 2 +
        ((label 1 : ℤ) : ℝ) ^ 2 +
        ((label 2 : ℤ) : ℝ) ^ 2) =
        (N : ℝ) ^ 2 + 1 / 2 :=
    mul_left_cancel₀ hq.ne' heq
  have hdouble :
      (2 : ℝ) *
        (((label 0 : ℤ) : ℝ) ^ 2 +
          ((label 1 : ℤ) : ℝ) ^ 2 +
          ((label 2 : ℤ) : ℝ) ^ 2) =
        2 * (N : ℝ) ^ 2 + 1 := by linarith
  have hinteger :
      (2 : ℤ) *
        ((label 0 : ℤ) ^ 2 +
          (label 1 : ℤ) ^ 2 +
          (label 2 : ℤ) ^ 2) =
        2 * (N : ℤ) ^ 2 + 1 := by
    exact_mod_cast hdouble
  omega

/-- At each half-integer squared radius the complete native finite count
eventually equals the complete continuum comparison count. The grid size
is allowed to depend on the chosen radius. -/
theorem half_integer_radius_native_count_eventually
    (boxLength : ℝ) (hbox : 0 < boxLength)
    (site : LeanDirac.InfiniteCubicSite) (N : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ hnonzero : L ≠ 0,
      @finiteSpectralCount L ⟨hnonzero⟩
        ((boxLength / L) ^ 2 *
          ((12 * (2 * Real.pi / boxLength) ^ 2) *
            ((N : ℝ) ^ 2 + 1 / 2))) =
        continuumSpectralCount boxLength
          ((12 * (2 * Real.pi / boxLength) ^ 2) *
            ((N : ℝ) ^ 2 + 1 / 2)) := by
  exact fixed_threshold_count_eventually boxLength _ site hbox
    (half_integer_radius_avoids boxLength hbox N)

end
end WeylC19
