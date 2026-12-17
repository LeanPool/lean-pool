/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Support
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.UpperExp
import Mathlib.Tactic.FieldSimp

/-! # A scalar bound for the final supports

Normalize the squared cycle weights by the highest slope to the power
twice the cycle count, including the matching saving. The recurrence for
derangement counts then involves the cycle count only through a concave
quadratic. Maximizing this quadratic gives a bound with one entry per
support, shared by all degrees.
-/

public section

namespace LiebAll.Cycles.Bands

variable {l J n k : ℕ}

/-- Four times an upper bound for the quadratic in the recurrence. -/
@[expose] def quadratic (J l : ℕ) : ℕ :=
  let j := (l+2)/2
  if 2*j ≤ J+1 then 4*j*(J+1-j) else (J+1)^2

theorem quadratic_ge (J : ℕ) (hk : 2 * k ≤ l) :
    4*(k+1)*(J-k) ≤ quadratic J l := by
  unfold quadratic
  dsimp only
  by_cases h : k ≤ J
  · split
    · generalize hj : (l+2)/2 = j at *
      have he : (k+1 : ℤ) ≤ ↑j := by omega
      have hf : (↑j : ℤ) + (k+1) ≤ J+1 := by omega
      zify [h, show j ≤ J+1 by omega]
      nlinarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hf)]
    · zify [h]
      nlinarith only [sq_nonneg (2*((k:ℤ)+1)-(J+1))]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), mul_zero]
    exact Nat.zero_le _

/-- Squared weight after normalization by the slope `7/50`. -/
@[expose] noncomputable def normalized (J l k : ℕ) : ℝ :=
  (derangementCount l k : ℝ) * ((k.factorial : ℝ) * J.descFactorial k)^2 *
    ((15/4 : ℝ)^2)^l /
      ((l.factorial : ℝ) * (((J:ℝ)* (7/50))^2 * ((15/4:ℝ)^2)^2)^k)

theorem normalized_nonneg (J l k : ℕ) : 0 ≤ normalized J l k := by
  unfold normalized
  positivity

theorem normalized_step (hJ : 0 < J) (l k : ℕ) :
    normalized J (l+2) (k+1) =
      ((l+1:ℝ) * (225/16) * normalized J (l+1) (k+1) +
        (((k+1:ℝ) * (↑(J-k : ℕ) : ℝ))^2 * 2500 / (49 * (J:ℝ)^2)) *
          normalized J l k) / (l+2:ℝ) := by
  have h := Nat.factorial_pos l
  unfold normalized
  rw [derangementCount_succ, Nat.factorial_succ (l+1), Nat.factorial_succ l,
    Nat.factorial_succ k, Nat.descFactorial_succ]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ _ k, pow_succ _ (l+1),
    pow_succ _ l]
  field_simp
  ring

/-- Two successive scalar bounds. -/
@[expose] def scalarPair (J : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | l+1 =>
    let z := scalarPair J l
    (z.2, ceilDiv ((l+1)*225*49*J^2*z.2 + 2500*quadratic J l ^2*z.1)
      (16*(l+2)*49*J^2))

/-- The scaled scalar coefficient bound used in the finite-tail estimate. -/
@[expose] def scalar (J l : ℕ) : ℕ := (scalarPair J l).1

theorem scalar_step (J l : ℕ) :
    scalar J (l+2) =
      ceilDiv ((l+1)*225*49*J^2*scalar J (l+1) + 2500*quadratic J l ^2*scalar J l)
        (16*(l+2)*49*J^2) := by
  simp only [scalar,scalarPair]

private theorem scalar_step_ge (hJ : 0 < J) (l : ℕ) :
    ((l+1:ℝ) * (225/16) * scalar J (l+1) +
      ((quadratic J l : ℝ)^2 * 2500 / (16 * 49 * (J:ℝ)^2)) * scalar J l) /
        (l+2:ℝ) ≤ scalar J (l+2) := by
  rw [scalar_step]
  apply le_trans _ (ceilDiv_ge _ _ (by positivity))
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  exact le_of_eq (by field_simp)

theorem normalized_le_scalar (hJ : 0 < J) (l k : ℕ) :
    normalized J l k ≤ scalar J l := by
  induction l using Nat.twoStepInduction generalizing k with
  | zero =>
    cases k with
    | zero => simp [normalized,derangementCount_zero_zero,scalar,scalarPair]
    | succ k =>
      rw [normalized, derangementCount_zero (by omega), Nat.cast_zero, zero_mul,
        zero_mul, zero_div]
      exact Nat.cast_nonneg _
  | one =>
    cases k with
    | zero => simp [normalized,derangementCount_succ_zero]
    | succ k =>
      rw [normalized, derangementCount_zero (by omega), Nat.cast_zero, zero_mul,
        zero_mul, zero_div]
      exact Nat.cast_nonneg _
  | more l ih₀ ih₁ =>
    cases k with
    | zero => simp [normalized,derangementCount_succ_zero]
    | succ k =>
      by_cases hk : 2*k ≤ l
      · rw [normalized_step hJ]
        apply le_trans _ (scalar_step_ge hJ l)
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply add_le_add (mul_le_mul_of_nonneg_left (ih₁ _) (by positivity))
        apply mul_le_mul _ (ih₀ k) (normalized_nonneg _ _ _) (by positivity)
        have hu : (4:ℝ)*(k+1)*(↑(J-k : ℕ) : ℝ) ≤ quadratic J l := by
          exact_mod_cast quadratic_ge J hk
        have hs := pow_le_pow_left₀ (by positivity) hu 2
        apply le_trans _ (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 2500)) (by positivity))
        exact le_of_eq (by field_simp; ring)
      · rw [normalized, derangementCount_zero (by omega), Nat.cast_zero, zero_mul,
          zero_mul, zero_div]
        exact Nat.cast_nonneg _

end LiebAll.Cycles.Bands
