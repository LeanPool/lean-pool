/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Elementary finite forward-shift filter. On a narrow frequency arc the
identity is approximated by a polynomial containing only *large positive*
powers (not inverse or backward translations). All estimates are explicit. -/

@[expose] public section
noncomputable section
namespace U22P
open Finset
/-- The retained binomial indices from `m` through `2 * m`, inclusive. -/
def highShifts (m : ℕ) := (range (2*m+1)).filter (fun j => m≤j)
/-- The signed product of binomial coefficients in the expanded forward-shift filter. -/
def shiftWeight (m j l : ℕ) : ℂ := ((2*m).choose j:ℂ)*((2*m-j).choose l:ℂ)*(-1)^l
/-- The forward-shift polynomial formed from the retained binomial terms. -/
def shiftFilter (m : ℕ) (z : ℂ) := ∑ j ∈ highShifts m, ∑ l ∈ range (2*m-j+1), shiftWeight m j l *
    z^(j+l)

theorem shiftWeight_norm (m j l : ℕ) : ‖shiftWeight m j l‖=((2*m).choose j:ℝ)*((2*m-j).choose
    l:ℝ) := by
  simp [shiftWeight,Complex.norm_mul,Complex.norm_pow,Complex.norm_natCast,
      show ‖(1:ℂ)‖=1 by simpa only [Nat.cast_one] using Complex.norm_natCast 1]

private theorem sum_choose_real (n : ℕ) : (∑ l ∈ range (n+1), (n.choose l:ℝ))=2^n := by
  exact_mod_cast Nat.sum_range_choose n

theorem shiftWeights_total (m : ℕ) : ∑ j ∈ highShifts m, ∑ l ∈ range (2*m-j+1), ‖shiftWeight m j
    l‖ ≤ 16^m := by
  simp only [shiftWeight_norm,←Finset.mul_sum,sum_choose_real]
  calc
    _ ≤ ∑ j ∈ highShifts m, ((2*m).choose j:ℝ)*2^(2*m) := by
      apply sum_le_sum; intro j _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _
          _)) (by positivity)
    _ ≤ ∑ j ∈ range (2*m+1), ((2*m).choose j:ℝ)*2^(2*m) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)
    _ = _ := by rw [←Finset.sum_mul,sum_choose_real,pow_mul]; norm_num; rw [←mul_pow]; norm_num

private theorem shift_block (m j : ℕ) (z : ℂ) :
    ∑ l ∈ range (2*m-j+1), shiftWeight m j l*z^(j+l) =
      z^j*(1-z)^(2*m-j)*((2*m).choose j:ℂ) := by
  rw [show (1-z:ℂ)=(-z)+1 by ring,add_pow,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro l _
  simp only [one_pow,mul_one,shiftWeight,pow_add,show -z=(-1:ℂ)*z by ring,mul_pow]; ring

theorem shiftFilter_error {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : ‖z‖ = 1) (ha : ‖1 - z‖ ≤ 1 / 16) :
    ‖1-shiftFilter m z‖ ≤ 1/4 := by
  let v (j : ℕ) := z^j*(1-z)^(2*m-j)*((2*m).choose j:ℂ)
  let U := range (2*m+1)
  let S := highShifts m
  have sub : S⊆U := filter_subset ..
  have tot : ∑ j ∈ U, v j=1 := by
    dsimp [v,U]; rw [←add_pow,show z+(1-z)=1 by ring,one_pow]
  have hi : shiftFilter m z=∑ j ∈ S, v j := by simp only [shiftFilter,shift_block]; rfl
  have eq : 1-shiftFilter m z=∑ j ∈ U\S, v j := by
    rw [←tot,hi]; exact sub_eq_of_eq_add ((Finset.sum_sdiff sub).symm)
  rw [eq]
  calc
    _ ≤ ∑ j ∈ U\S, ‖v j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ U\S, (1/16:ℝ)^m*((2*m).choose j:ℝ) := by
      apply sum_le_sum; intro j hj
      obtain ⟨hu,hs⟩ := mem_sdiff.mp hj
      have lt : j<m := by by_contra! h; exact hs (mem_filter.mpr ⟨hu,h⟩)
      have le : m≤2*m-j := by omega
      simp only [v,Complex.norm_mul,Complex.norm_pow,hz,one_pow,one_mul,Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (pow_le_pow_left₀ (norm_nonneg _) ha _).trans (pow_le_pow_of_le_one (by norm_num)
          (by norm_num) le)
    _ ≤ ∑ j ∈ U, (1/16:ℝ)^m*((2*m).choose j:ℝ) := sum_le_sum_of_subset_of_nonneg sdiff_subset
        (by intros; positivity)
    _ = (1/4:ℝ)^m := by dsimp [U]; rw [←Finset.mul_sum,sum_choose_real,pow_mul,←mul_pow]; norm_num
    _ ≤ _ := by
      simpa using pow_le_pow_of_le_one (show (0:ℝ)≤1/4 by norm_num) (show (1/4:ℝ)≤1 by norm_num) hm

end U22P
