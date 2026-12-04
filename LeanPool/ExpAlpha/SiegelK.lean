/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.Tactic.TypeStar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Siegel's lemma over a number field (from Mathlib), with an explicit nonnegative constant.
-/

@[expose] public section

open NumberField

namespace ExpAlpha

theorem house_coe_one (K : Type*) [Field K] [NumberField K] : house ((1 : 𝓞 K) : K) = 1 := by
  classical
  have e : ((1 : 𝓞 K) : K) = ((1 : ℤ) : K) := by simp
  rw [e, house_intCast]
  simp

theorem siegelK_aux.{u, v, w} (K : Type u) [Field K] [NumberField K] (c : ℝ)
    (hc : ∀ (α : Type v) (β : Type w) [Fintype α] [Fintype β] (a : Matrix α β (𝓞 K)) (A : ℝ),
      a ≠ 0 → 0 < Fintype.card α → Fintype.card α < Fintype.card β →
      (∀ k l, house (algebraMap (𝓞 K) K (a k l)) ≤ A) →
      ∃ ξ : β → 𝓞 K, ξ ≠ 0 ∧ a.mulVec ξ = 0 ∧ ∀ l, house (ξ l : K)
        ≤ c * (c * (Fintype.card β : ℝ) * A)
          ^ ((Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - (Fintype.card α : ℝ)))) :
    ∃ c0 : ℝ, 1 ≤ c0 ∧
      ∀ (α : Type v) (β : Type w) [Fintype α] [Fintype β] (a : Matrix α β (𝓞 K)) (A : ℝ),
      0 < Fintype.card α → Fintype.card α < Fintype.card β → 1 ≤ A →
      (∀ k l, house (algebraMap (𝓞 K) K (a k l)) ≤ A) →
      ∃ ξ : β → 𝓞 K, ξ ≠ 0 ∧ a.mulVec ξ = 0 ∧ ∀ l, house (ξ l : K)
        ≤ c0 * (c0 * (Fintype.card β : ℝ) * A)
          ^ ((Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - (Fintype.card α : ℝ))) := by
  classical
  refine ⟨max 1 |c|, le_max_left _ _, ?_⟩
  intro α β _ _ a A hp hpq hA1 hA
  have hc0 : (1 : ℝ) ≤ max 1 |c| := le_max_left _ _
  have hc0' : (0 : ℝ) ≤ max 1 |c| := by linarith
  have hq1 : (1 : ℝ) ≤ (Fintype.card β : ℝ) := by
    have h : 1 ≤ Fintype.card β := by omega
    exact_mod_cast h
  have hy : (0 : ℝ) ≤ (Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - (Fintype.card α : ℝ)) := by
    apply div_nonneg (Nat.cast_nonneg _)
    have h : (Fintype.card α : ℝ) ≤ (Fintype.card β : ℝ) := by exact_mod_cast hpq.le
    linarith
  have hbase : (1 : ℝ) ≤ max 1 |c| * (Fintype.card β : ℝ) * A := by
    have h1 : (1 : ℝ) ≤ max 1 |c| * (Fintype.card β : ℝ) := one_le_mul_of_one_le_of_one_le hc0 hq1
    exact one_le_mul_of_one_le_of_one_le h1 hA1
  by_cases ha : a = 0
  · have hβ : Nonempty β := Fintype.card_pos_iff.mp (by omega)
    refine ⟨fun _ => 1, ?_, ?_, ?_⟩
    · intro h
      have h1 : (1 : 𝓞 K) = 0 := congrFun h (Classical.arbitrary β)
      exact one_ne_zero h1
    · rw [ha]
      simp
    · intro l
      change house ((1 : 𝓞 K) : K) ≤ _
      rw [house_coe_one]
      have h1 := Real.one_le_rpow hbase hy
      exact one_le_mul_of_one_le_of_one_le hc0 h1
  · obtain ⟨ξ, hξ, hmul, hb⟩ := hc α β a A ha hp hpq hA
    refine ⟨ξ, hξ, hmul, ?_⟩
    intro l
    refine (hb l).trans ?_
    have hA0 : (0 : ℝ) ≤ A := by linarith
    have hq0 : (0 : ℝ) ≤ (Fintype.card β : ℝ) := Nat.cast_nonneg _
    have h1 : c * (c * (Fintype.card β : ℝ) * A)
          ^ ((Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - (Fintype.card α : ℝ)))
        ≤ |c| * |(c * (Fintype.card β : ℝ) * A)
          ^ ((Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - (Fintype.card α : ℝ)))| :=
      (le_abs_self _).trans (abs_mul _ _).le
    have h2 := Real.abs_rpow_le_abs_rpow (c * (Fintype.card β : ℝ) * A)
      ((Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - (Fintype.card α : ℝ)))
    have h3 : |c * (Fintype.card β : ℝ) * A| ≤ max 1 |c| * (Fintype.card β : ℝ) * A := by
      rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg hA0]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hq0) hA0
    have h4 := Real.rpow_le_rpow (abs_nonneg _) h3 hy
    exact h1.trans (mul_le_mul (le_max_right _ _) (h2.trans h4) (abs_nonneg _) hc0')

theorem siegelK.{u, v, w} (K : Type u) [Field K] [NumberField K] :
    ∃ c0 : ℝ, 1 ≤ c0 ∧
      ∀ (α : Type v) (β : Type w) [Fintype α] [Fintype β] (a : Matrix α β (𝓞 K)) (A : ℝ),
      0 < Fintype.card α → Fintype.card α < Fintype.card β → 1 ≤ A →
      (∀ k l, house (algebraMap (𝓞 K) K (a k l)) ≤ A) →
      ∃ ξ : β → 𝓞 K, ξ ≠ 0 ∧ a.mulVec ξ = 0 ∧ ∀ l, house (ξ l : K)
        ≤ c0 * (c0 * (Fintype.card β : ℝ) * A)
          ^ ((Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - (Fintype.card α : ℝ))) := by
  classical
  exact siegelK_aux K _ (fun _ _ _ _ a _ ha hp hpq hA =>
    NumberField.house.exists_ne_zero_int_vec_house_le K a ha hp hpq rfl hA rfl)

end ExpAlpha
