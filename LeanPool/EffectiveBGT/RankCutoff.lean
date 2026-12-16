/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.QuasipolyExponents
public import LeanPool.EffectiveBGT.RankChart

/-! A logarithmic number of digits fits at a cost of at most
u+2 dyadic halvings. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset Local Local.Paths Gap.Small
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {K : Local.Budget} {A : Finset G}
  {u E i : ℕ}

open Classical in
/-- The small chart radius obtained after paying `u` bits. -/
def tiny (u : ℕ) := (1 / 1000 : ℝ) / 2 ^ u

open Classical in
theorem tiny_pos (u : ℕ) : 0 < tiny u := by unfold tiny; positivity
open Classical in
theorem tiny_max (u : ℕ) : tiny u ≤ 1 / 1000 :=
  div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

open Classical in
theorem tiny_quarter (u : ℕ) : (1 / 1000 : ℝ) / 2 ^ (u + 2) ≤ tiny u / 4 := by
  rw [tiny, pow_add, div_div (1 / 1000 : ℝ)]
  norm_num

open Classical in
theorem digits_small (l : i ≤ 7 * u + 1) : i * (tiny u / 10) ≤ (200 : ℝ) := by
  have a : (i : ℝ) ≤ 8 * 2 ^ u := by exact_mod_cast (show i ≤ 8 * 2 ^ u from by
    have := Nat.lt_two_pow_self (n := u)
    omega)
  apply (mul_le_mul_of_nonneg_right a (div_nonneg (tiny_pos u).le (by norm_num))).trans
  unfold tiny
  rw [← mul_div_assoc, mul_assoc, mul_div_cancel₀ _ (by positivity)]
  norm_num

open Classical in
theorem digit_room
    {B : Finset G} {K' : Local.Budget} (C : (Global.total G).Covered K' B)
    (R : Regular (Global.total G) B K') (loc : (Global.total G).power B 200 ⊆ (Global.total
        G).power A 4)
    (l : i ≤ 7 * u + 1) : (innerSet C R (tiny u / 10)) ^ i ⊆ A ^ 4 := by
  intro x hx
  have v : x ∈ (Global.total G).power (innerSet C R (tiny u / 10)) i := by
    rw [Global.power]
    exact hx
  obtain ⟨w, ⟨len, mem⟩, p⟩ := v
  have e := R.fold C (show 0 ≤ tiny u / 10 by have := tiny_pos u; positivity) w
    (fun z hz => (mem_innerSet C R).mp (mem z hz)) (by rw [len]; exact digits_small l)
  rw [product_val p] at e
  have f := loc (pad C e.1.1 (by decide) le_rfl)
  rwa [Global.power] at f

open Classical in
theorem small_cost (h : Root.Size u) :
    (u ^ 3502 + (u ^ 7006) ^ 1650) * (u + 2 + 1) ≤ u ^ projectedRootDigitExponent := by
  rw [← pow_mul, show 7006 * 1650 = projectedRootBudgetExponent by rfl]
  have z := h.pow (by decide : 3502 ≤ projectedRootBudgetExponent)
  have f : 2 * (u + 2 + 1) ≤ u ^ 2 := by nlinarith [h.lower]
  rw [show projectedRootDigitExponent=projectedRootBudgetExponent + 2 by decide, pow_add]
  have bound : u ^ 3502 + u ^ projectedRootBudgetExponent ≤ u ^ projectedRootBudgetExponent * 2 :=
    by omega
  exact ((Nat.mul_le_mul_right _ bound).trans_eq (mul_assoc _ _ _)).trans (Nat.mul_le_mul_left _ f)

end BGT.Layers
