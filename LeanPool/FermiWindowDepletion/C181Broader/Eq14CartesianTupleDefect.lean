/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Eq14 Cartesian Tuple Defect -/

public section
noncomputable section
open scoped BigOperators

namespace C181Broader

private theorem one_sub_finset_prod_le_sum_defects {I : Type*}
    (ells : I → ℝ) (h₀ : ∀ i, 0 ≤ ells i) (h₁ : ∀ i, ells i ≤ 1) (s : Finset I) :
    1 - (∏ i ∈ s, ells i) ≤ ∑ i ∈ s, (1 - ells i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hp : (∏ j ∈ s, ells j) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => h₀ _) (fun _ _ => h₁ _)
    calc
      _ = (1 - ells i) + ells i * (1 - ∏ j ∈ s, ells j) := by ring
      _ ≤ (1 - ells i) + 1 * (1 - ∏ j ∈ s, ells j) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (h₁ i) (sub_nonneg.mpr hp))
      _ ≤ _ := by
        rw [one_mul]
        exact add_le_add le_rfl ih

/-- Frozen Eq. (17) and the exact high-tuple log error used in Eq. (47).
The distinguished index has maximal defect (hence minimal individual
negative log defect), and the product uses all n original factors.
This finite comparison makes no claim that a tuple is a native eigenmode;
that separate identification is needed to apply it to the Cartesian law. -/
theorem eq14_native_cartesian_tuple_defect {n : ℕ} (hn : 0 < n)
    (ells : Fin n → ℝ) (h₀ : ∀ i, 0 ≤ ells i) (h₁ : ∀ i, ells i < 1) :
    ∃ i₀ : Fin n,
      (∀ i, 1 - ells i ≤ 1 - ells i₀) ∧
      (1 - ells i₀ ≤ 1 - (∏ i, ells i)) ∧
      (1 - (∏ i, ells i) ≤ (n : ℝ) * (1 - ells i₀)) ∧
      0 ≤ -Real.log (1 - ells i₀) - (-Real.log (1 - ∏ i, ells i)) ∧
      -Real.log (1 - ells i₀) - (-Real.log (1 - ∏ i, ells i)) ≤ Real.log (n : ℝ) := by
  have hNE : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hmax⟩ := (Finset.univ : Finset (Fin n)).exists_max_image
    (fun i => 1 - ells i) hNE
  have hmax' (i : Fin n) : 1 - ells i ≤ 1 - ells i₀ := hmax i (Finset.mem_univ i)
  have hProd : (∏ i, ells i) ≤ ells i₀ := by
    simpa only [Finset.prod_singleton] using
      (Finset.prod_le_prod_of_subset_of_le_one₀ (f := ells)
        (Finset.subset_univ ({i₀} : Finset (Fin n))) (fun i _ => h₀ i)
        (fun i _ _ => (h₁ i).le))
  have hl : 1 - ells i₀ ≤ 1 - ∏ i, ells i := sub_le_sub_left hProd 1
  have hu : 1 - (∏ i, ells i) ≤ (n : ℝ) * (1 - ells i₀) := calc
    _ ≤ ∑ i, (1 - ells i) := one_sub_finset_prod_le_sum_defects ells h₀
      (fun i => (h₁ i).le) Finset.univ
    _ ≤ ∑ _i : Fin n, (1 - ells i₀) := Finset.sum_le_sum (fun i _ => hmax' i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hδ : 0 < 1 - ells i₀ := sub_pos.mpr (h₁ i₀)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlowLog := Real.log_le_log hδ hl
  have hhighLog := Real.log_le_log (hδ.trans_le hl) hu
  rw [Real.log_mul hnR.ne' hδ.ne'] at hhighLog
  exact ⟨i₀, hmax', hl, hu, by linarith only [hlowLog], by linarith only [hhighLog]⟩

end C181Broader
