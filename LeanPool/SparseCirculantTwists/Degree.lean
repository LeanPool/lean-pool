/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! A binary code indexed by the distinct neighbours of zero. Each opposite
pair stores one quarter - circle index, and an involution needs only one bit. -/

@[expose] public section

namespace Twist

variable {n : ℕ} [NeZero n]

private theorem quarter_lt_four (x : ZMod n) : 4 * x.val / n < 4 := by
  apply (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr
  exact Nat.mul_lt_mul_of_pos_left x.val_lt (by decide)

/-- The lower-valued jump of a pair stores the low bit. The other jump stores
the high bit of the same index. A self - inverse jump stores a zero test. -/
private def jumpBit (j a : ZMod n) : Fin 2 :=
  if a.val < (-a).val then
    ⟨4 * (j * a).val / n % 2, Nat.mod_lt _ (by decide)⟩
  else if (-a).val < a.val then
    ⟨4 * (j * -a).val / n / 2, by have := quarter_lt_four (j * -a); omega⟩
  else if j * a = 0 then 0 else 1

private theorem pair_decode {j k a : ZMod n} (ha : a.val < (-a).val)
    (lo : jumpBit j a = jumpBit k a) (hi : jumpBit j (-a) = jumpBit k (-a)) :
    4 * (j * a).val / n = 4 * (k * a).val / n := by
  have h₀ := congrArg Fin.val lo
  have h₁ := congrArg Fin.val hi
  simp only [jumpBit, neg_neg, ha, ite_true, not_lt_of_ge ha.le, ite_false] at h₀ h₁
  omega

private theorem self_decode {j k a : ZMod n} (ha : -a = a)
    (h : jumpBit j a = jumpBit k a) : j * a = k * a := by
  simp only [jumpBit, ha, lt_self_iff_false, ite_false] at h
  by_cases hj : j * a = 0
  · by_cases hk : k * a = 0
    · exact hj.trans hk.symm
    · simp [hj, hk] at h
  by_cases hk : k * a = 0
  · simp [hj, hk] at h
  have hneg (t : ZMod n) (ht : t * a ≠ 0) : (t * a).val = n - (t * a).val := by
    have hv := ZMod.neg_val (t * a)
    rw [ite_eq_right ht, ← mul_neg, ha] at hv
    exact hv
  have := hneg j hj
  have := hneg k hk
  have := (j * a).val_lt
  have := (k * a).val_lt
  apply ZMod.val_injective n
  omega

/-- On a symmetric set of jumps the number of bits needed is at most its size.
This includes the order - two jump, even when the degree is odd. -/
theorem binary_collision (S : Finset (ZMod n)) (hs : ∀ a ∈ S, -a ∈ S)
    (h : 2 ^ S.card < n) :
    ∃ j k : ZMod n, j ≠ k ∧ ∀ a ∈ S,
      (4 * (j * a).val / n = 4 * (k * a).val / n ∨
       4 * (j * -a).val / n = 4 * (k * -a).val / n) := by
  classical
  let code (j : ZMod n) (a : S) := jumpBit j a.val
  have hc : Fintype.card (↥S → Fin 2) < Fintype.card (ZMod n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card]
    exact h
  obtain ⟨j, k, hjk, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt code hc
  refine ⟨j, k, hjk, ?_⟩
  intro a ha
  have lo : jumpBit j a = jumpBit k a := congrFun heq ⟨a, ha⟩
  have hi : jumpBit j (-a) = jumpBit k (-a) := congrFun heq ⟨-a, hs a ha⟩
  rcases lt_trichotomy a.val (-a).val with hlt | he | hgt
  · exact Or.inl (pair_decode hlt lo hi)
  · left
    rw [self_decode (ZMod.val_injective n he.symm) lo]
  · right
    apply pair_decode _ hi
    · simpa only [neg_neg] using lo
    · simpa only [neg_neg] using hgt

theorem pow_two_lt_of_lt_logb {d : ℕ} (h : (d : ℝ) < Real.logb 2 n) : 2 ^ d < n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (NeZero.pos n)
  have hr := (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) hn).mp h
  rw [Real.rpow_natCast] at hr
  exact_mod_cast hr

theorem pow_two_lt_of_lt_logb_sub_one {d : ℕ} (h : (d : ℝ) < Real.logb 2 n - 1) :
    2 ^ d < n :=
  pow_two_lt_of_lt_logb (h.trans (sub_lt_self _ zero_lt_one))

end Twist
