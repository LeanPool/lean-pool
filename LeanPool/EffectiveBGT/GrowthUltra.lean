/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GrowthGap
public import LeanPool.EffectiveBGT.ProfileScale

/-! # Growth ultra in the approximate-group development -/

@[expose] public section

namespace BGT.Balls
open Real Finset Global
open scoped Pointwise
variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
variable (one : (1 : G) ∈ S) (sym : ∀ x ∈ S, x⁻¹ ∈ S)
  (gen : Subgroup.closure (S : Set G) = ⊤)
include one sym gen

/-- Above the initial threshold, spaced translates also handle every
exponent through 0.999. This avoids charging ceiling losses at tiny d. -/
theorem finite_low {R : ℕ} (big : 16 ≤ R) {d : ℝ} (low : d ≤ 0.999)
    (large : 1000000 ≤ log R) (bound : ((S ^ R).card : ℝ) ≤ (R : ℝ) ^ d * S.card) : Finite G := by
  by_contra h
  let n := (R - 1) / 3
  have e : 3 * n + 1 ≤ R := by unfold n; omega
  have t := (spaced one sym gen ⟨h⟩ n).trans (card_le_card (pow_subset_pow_right one e))
  have p : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_, one⟩)
  have b : ((n + 1 : ℕ) : ℝ) ≤ (R : ℝ) ^ d := by
    apply le_of_mul_le_mul_right _ p
    exact (by exact_mod_cast t : ((n + 1 : ℕ) : ℝ) * S.card ≤ (↑(S ^ R).card : ℝ)).trans bound
  have rp : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have c : (R : ℝ) ≤ 3 * ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show R ≤ 3 * (n + 1) by unfold n; omega)
  apply not_lt_of_ge (c.trans (mul_le_mul_of_nonneg_left b (by norm_num)))
  rw [rpow_def_of_pos rp]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (by linarith [add_one_le_exp 2] : 3 ≤ exp (2 : ℝ)) (exp_pos _).le)
  rw [← exp_add]
  exact (exp_lt_exp.mpr (by linarith only [large,
    mul_le_mul_of_nonneg_left low (show 0 ≤ log R by linarith)] :
    2 + log R * d < log R)).trans_eq (exp_log rp)

theorem profile_index {R : ℕ} (big : 16 ≤ R) {d : ℝ} (hd : 0.999 < d)
    (large : 1000000 ≤ log R) (budget : exp (56 * d + 195.6) ≤ log R)
    (bound : ((S ^ R).card : ℝ) ≤ (R : ℝ) ^ d * S.card) :
    ∃ V : Subgroup G, V.FiniteIndex ∧ Group.IsNilpotent V := by
  have r : 1 < (R : ℝ) := by exact_mod_cast (show 1 < R by omega)
  have pos : 0 < d := by linarith
  obtain ⟨t, lo, good⟩ := select_scale one pos r large bound
  let k := ⌈exp (0.7 * d)⌉₊
  let K : Local.Budget := ⟨k, 1⟩
  have hk : 2 ≤ k := (slow_parameter hd).1
  have hK : 1 ≤ K.base := by
    change 1 ≤ (k : ℝ)
    exact_mod_cast (show 1 ≤ k by omega)
  have keq : Local.param K = k := by
    change max 2 ⌈(k : ℝ)⌉₊ = k
    rw [Nat.ceil_natCast, max_eq_right hk]
  have beq : Local.branch K = 1 := by
    unfold Local.branch
    exact max_eq_left (min_le_left 1 _)
  have h : (total G).Covered K (S ^ t) := by
    refine ⟨⟨one_mem_pow one, symmetric sym t⟩, fun w _ => ⟨_, product w⟩,.inr ?_⟩
    intro i hi
    refine ⟨(S ^ t) ^ (i + 1), by rw [power],?_⟩
    rw [← pow_mul, keq, beq]
    exact (good (i + 1) (by omega) (by omega)).trans
      (mul_le_mul_of_nonneg_right (slow_multiplier pos (Nat.le_ceil _) i) (Nat.cast_nonneg _))
  obtain ⟨U, _, _, _, ⟨V, fv, nil⟩, _, _, _, _, small⟩ := structure_profile hK h le_rfl le_rfl
  apply descend_index U _ V fv nil
  by_contra inf
  rw [keq, beq] at small
  have cost := (profile_cost budget (slow_parameter hd).2).trans_le lo
  have lt : 2 ^ (512 * Local.Paths.bits k 1 ^ 2) < t := by exact_mod_cast cost
  have c := (coset_growth one sym gen U inf t).trans small
  exact not_lt_of_ge (Nat.le_of_succ_le c) lt

end BGT.Balls

namespace BGT
open scoped Pointwise

/-- A stronger threshold for Corollary 1.4 of
[arXiv:2612.19666v1](https://arxiv.org/html/2612.19666v1), using simultaneous control of powers. -/
theorem corollary14Ultra : Corollary14Ultra := by
  intro G inst dec S one sym gen R big bound
  let d := (1 : ℝ) / 252 * Real.log (Real.log R)
  have r : 1 < (R : ℝ) := by exact_mod_cast (show 1 < R by omega)
  have eq : Real.exp (252 * d) = Real.log R := by
    rw [show 252 * d = Real.log (Real.log R) by unfold d; ring, Real.exp_log (Real.log_pos r)]
  rcases le_or_gt d (1 / 2) with low | high
  · have : Finite G := Balls.small_growth one sym gen big low bound
    exact ⟨⊥, inferInstance, inferInstance⟩
  rcases le_or_gt d 0.999 with low | high'
  · have : Finite G := Balls.finite_low one sym gen big low
      ((Balls.large_log high).trans_eq eq) bound
    exact ⟨⊥, inferInstance, inferInstance⟩
  apply Balls.profile_index one sym gen big high' ((Balls.large_log high).trans_eq eq) _ bound
  exact (Real.exp_le_exp.mpr (by linarith : 56 * d + 195.6 ≤ 252 * d)).trans_eq eq

/-- Keeping the fixed cost separate improves the leading coefficient to 1/56. -/
theorem corollary14Adaptive : Corollary14Adaptive := by
  intro G inst dec S one sym gen R big bound
  let L := Real.log (Real.log R)
  let d := (L - 196) / 56
  rcases le_total d (1 / 252 * L) with low | high
  · rw [max_eq_left low] at bound
    exact corollary14Ultra G S one sym gen R big bound
  rw [max_eq_right high] at bound
  have r : 1 < (R : ℝ) := by exact_mod_cast (show 1 < R by omega)
  have eq : Real.exp L = Real.log R := Real.exp_log (Real.log_pos r)
  have hd : 1 ≤ d := by unfold d at *; linarith
  apply Balls.profile_index one sym gen big (by linarith : 0.999 < d) _ _ bound
  · apply (Balls.large_log (by norm_num : (1 : ℝ) / 2 < 1)).trans
    exact (Real.exp_le_exp.mpr (by unfold d at hd; linarith : 252 * 1 ≤ L)).trans_eq eq
  · exact (Real.exp_le_exp.mpr (by unfold d; linarith : 56 * d + 195.6 ≤ L)).trans_eq eq

end BGT
