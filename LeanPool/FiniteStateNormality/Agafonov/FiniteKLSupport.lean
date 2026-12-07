/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FiniteKLRisk

/-!
# Finite KL Support
-/

@[expose] public section

namespace Agafonov.LetterDistribution
open scoped BigOperators ENNReal

/-- Gibbs nonnegativity on the whole nonsingular support boundary, allowing
zero coordinates in either distribution. -/
theorem klBits_sum_nonneg_of_support {b : ℕ} (α β : LetterDistribution b)
    (hs : ∀ a, 0 < α.prob a → 0 < β.prob a) :
    0 ≤ (∑ a, α.prob a * Real.log (α.prob a / β.prob a)) / Real.log 2 := by
  have hp (a : Fin b) : α.prob a * Real.log (β.prob a / α.prob a) ≤
      β.prob a - α.prob a := by
    by_cases ha : α.prob a = 0
    · simpa [ha] using β.nonneg a
    · have ha' : 0 < α.prob a := lt_of_le_of_ne (α.nonneg a) (Ne.symm ha)
      have h := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (hs a ha') ha')) (α.nonneg a)
      have he : α.prob a * (β.prob a / α.prob a - 1) = β.prob a - α.prob a := by
        field_simp [ha]
      rwa [he] at h
  have he (a : Fin b) : α.prob a * Real.log (α.prob a / β.prob a) =
      -(α.prob a * Real.log (β.prob a / α.prob a)) := by
    by_cases ha : α.prob a = 0
    · simp [ha]
    · have ha' : 0 < α.prob a := lt_of_le_of_ne (α.nonneg a) (Ne.symm ha)
      rw [Real.log_div ha (ne_of_gt (hs a ha')),
        Real.log_div (ne_of_gt (hs a ha')) ha]
      ring
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hp a)
  simp only [Finset.sum_sub_distrib, β.sum_eq_one, α.sum_eq_one, sub_self] at hsum
  simp only [he, Finset.sum_neg_distrib]
  exact div_nonneg (neg_nonneg.mpr hsum) (Real.log_pos (by norm_num)).le

/-- Whenever the extended KL is finite, its real value is the literal signed
sum, even for empirical laws with zero coordinates. -/
theorem klBits_finite_value {b : ℕ} (α β : LetterDistribution b)
    (hfin : α.klBits β ≠ ∞) :
    (α.klBits β).toReal =
      (∑ a, α.prob a * Real.log (α.prob a / β.prob a)) / Real.log 2 := by
  have hs (a : Fin b) (ha : 0 < α.prob a) : 0 < β.prob a := by
    apply lt_of_le_of_ne (β.nonneg a)
    intro hz
    exact hfin (α.klBits_of_zero β a ha hz.symm)
  have hnot : ¬ ∃ a, 0 < α.prob a ∧ β.prob a = 0 := by
    intro h
    exact hfin ((α.klBits_eq_top_iff β).mpr h)
  rw [klBits, ite_eq_right hnot, ENNReal.toReal_ofReal (α.klBits_sum_nonneg_of_support β hs)]

end Agafonov.LetterDistribution
