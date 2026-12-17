/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Checker
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Endpoints
import Mathlib.Tactic.FieldSimp

/-! # Integer upper bounds on the exponential and the hook cost

Start with the reciprocal linear bound at one part in `2^30` of the
argument, and round upwards after each squaring. The
same scale can be used for every order and every support.
-/

public section

namespace LiebAll.Cycles

open Real

/-- Ceiling division of natural numbers for the positive denominators in the certificates. -/
@[expose] def ceilDiv (a b : ℕ) := (a + (b-1)) / b

/-- Repeated squaring at fixed scale K with upward rounding at each step. -/
@[expose] def squareUp (K v : ℕ) : ℕ → ℕ
  | 0 => v
  | j+1 =>
    let y := squareUp K v j
    ceilDiv (y*y) K

theorem squareUp_ge {K v : ℕ} (hK : 0 < K) {x : ℝ} (hv : K * exp x ≤ v) (j : ℕ) :
    K * exp (2^j * x) ≤ (squareUp K v j : ℝ) := by
  have hK' : (0:ℝ) < K := Nat.cast_pos.mpr hK
  induction j with
  | zero => simpa only [squareUp, pow_zero, one_mul] using hv
  | succ j ih =>
    rw [squareUp, ceilDiv]
    apply le_trans _ (ceilDiv_ge _ _ hK)
    rw [Nat.cast_mul, le_div_iff₀ hK']
    apply le_trans _ (mul_self_le_mul_self (by positivity) ih)
    rw [show (2:ℝ)^(j+1)*x = 2^j*x + 2^j*x by rw [pow_succ]; ring, exp_add]
    exact le_of_eq (by ring)

/-- The fixed-point exponential upper bound formed by upward-rounded squaring. -/
@[expose] def upperExp (K a b : ℕ) : ℕ :=
  squareUp K (ceilDiv (K * (b*2^30)) (b*2^30-a)) 30

theorem upperExp_ge {K a b : ℕ} (hK : 0 < K) (hb : 0 < b) (ha : a < b * 2 ^ 30) :
    K * exp (a / (b:ℝ)) ≤ (upperExp K a b : ℝ) := by
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have ha' : (a:ℝ) < (b:ℝ)*2^30 := by exact_mod_cast ha
  let t := (a:ℝ) / ((b:ℝ)*2^30)
  have ht : t < 1 := (div_lt_one (by positivity)).mpr ha'
  have hv : K * exp t ≤ (ceilDiv (K * (b*2^30)) (b*2^30-a) : ℝ) := by
    apply (mul_le_mul_of_nonneg_left
      (exp_bound_div_one_sub_of_interval (by unfold t; positivity) ht) (Nat.cast_nonneg K)).trans
    apply le_trans _ (ceilDiv_ge _ _ (Nat.sub_pos_of_lt ha))
    rw [Nat.cast_sub ha.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpos := sub_pos.mpr ha'
    unfold t
    exact le_of_eq (by field_simp)
  have h := squareUp_ge hK hv 30
  rwa [show (2:ℝ)^30*t = a/b by unfold t; field_simp] at h

/-- Rational upper bound on the hook cost at order `n` and support `l`,
with `a/b` bounding the exponential rate. -/
@[expose] def hookPoint (K a b l n : ℕ) : ℕ × ℕ :=
  (upperExp K (a*n) b, K * n.descFactorial l)

theorem hookPoint_sound {K a b l n : ℕ} {z : ℝ}
    (hK : 0 < K) (hb : 0 < b) (ha : a * n < b * 2 ^ 30) (hl : l ≤ n)
    (hz : z ≤ a / (b : ℝ)) :
    0 < (hookPoint K a b l n).2 ∧
    hookCost z l n ≤ (hookPoint K a b l n).1 / ((hookPoint K a b l n).2 : ℝ) := by
  have hd := Nat.descFactorial_pos.mpr hl
  refine ⟨Nat.mul_pos hK hd, ?_⟩
  simp only [hookPoint, hookCost, Nat.cast_mul]
  rw [← div_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (le_div_iff₀ (Nat.cast_pos.mpr hK : (0:ℝ) < K)).mpr
  rw [mul_comm]
  apply le_trans _ (upperExp_ge hK hb ha)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [exp_le_exp, Nat.cast_mul, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg _)

/-- Maximum by exact cross multiplication. -/
@[expose] def maxRatio (p q : ℕ × ℕ) :=
  if p.1*q.2 ≤ q.1*p.2 then q else p

theorem maxRatio_sound {p q : ℕ × ℕ} (hp : 0 < p.2) (hq : 0 < q.2) :
    0 < (maxRatio p q).2 ∧
    max (p.1 / (p.2 : ℝ)) (q.1 / (q.2 : ℝ)) =
      (maxRatio p q).1 / ((maxRatio p q).2 : ℝ) := by
  have hp' : (0:ℝ) < p.2 := Nat.cast_pos.mpr hp
  have hq' : (0:ℝ) < q.2 := Nat.cast_pos.mpr hq
  unfold maxRatio
  split
  · rename_i h
    exact ⟨hq,max_eq_right ((div_le_div_iff₀ hp' hq').mpr (by exact_mod_cast h))⟩
  · rename_i h
    exact ⟨hp,max_eq_left ((div_le_div_iff₀ hq' hp').mpr (by exact_mod_cast (le_of_not_ge h)))⟩

/-- Uniform rational hook estimate on a whole order band. -/
@[expose] def hook (K a b lo hi l : ℕ) : ℕ × ℕ :=
  maxRatio (hookPoint K a b l (max lo l)) (hookPoint K a b l hi)

theorem hook_sound {K a b lo hi l : ℕ} {z : ℝ}
    (hK : 0 < K) (hb : 0 < b) (ha : a * hi < b * 2 ^ 30) (hlo : lo ≤ hi) (hl : l ≤ hi)
    (hz : z ≤ a / (b : ℝ)) :
    0 < (hook K a b lo hi l).2 ∧
    max (hookCost z l (max lo l)) (hookCost z l hi) ≤
      (hook K a b lo hi l).1 / ((hook K a b lo hi l).2 : ℝ) := by
  have ha' := (Nat.mul_le_mul_left a (max_le hlo hl)).trans_lt ha
  obtain ⟨h₁,hu⟩ := hookPoint_sound hK hb ha' (le_max_right lo l) hz
  obtain ⟨h₂,hv⟩ := hookPoint_sound hK hb ha hl hz
  obtain ⟨hp,he⟩ := maxRatio_sound h₁ h₂
  exact ⟨hp,(max_le_max hu hv).trans_eq he⟩

end LiebAll.Cycles
