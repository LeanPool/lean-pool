/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination

/-! # Arithmetic of scalar frequencies and coprime lifts -/

@[expose] public section

namespace Chowla.Lift

/-- A bound for the distance of a real representative to zero in ℝ/ℤ. -/
def Near (x ε : ℝ) : Prop := ∃ n : ℤ, |x - n| ≤ ε

namespace Near

variable {x y ε η : ℝ}

theorem of_abs (h : |x| ≤ ε) : Near x ε :=
  ⟨0, by simpa using h⟩

theorem of_eq (k : ℤ) (h : x = k) : Near x 0 :=
  ⟨k, by simp [h]⟩

theorem nonneg (h : Near x ε) : 0 ≤ ε := by
  obtain ⟨_, he⟩ := h
  exact (abs_nonneg _).trans he

theorem mono (h : Near x ε) (he : ε ≤ η) : Near x η := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hk.trans he⟩

theorem neg (h : Near x ε) : Near (-x) ε := by
  obtain ⟨k, hk⟩ := h
  refine ⟨-k, ?_⟩
  rw [Int.cast_neg, neg_sub_neg, abs_sub_comm]
  exact hk

theorem add (h : Near x ε) (h' : Near y η) : Near (x + y) (ε + η) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := h'
  refine ⟨k + l, ?_⟩
  rw [Int.cast_add, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hk hl)

theorem sub (h : Near x ε) (h' : Near y η) : Near (x - y) (ε + η) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem nat_mul (h : Near x ε) (m : ℕ) : Near (m * x) (m * ε) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨m * k, ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, ← mul_sub, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)

theorem pow_mul (h : Near x ε) (m d : ℕ) : Near ((m : ℝ) ^ d * x) ((m : ℝ) ^ d * ε) := by
  simpa only [Nat.cast_pow] using h.nat_mul (m ^ d)

theorem exact_iff : Near x 0 ↔ ∃ k : ℤ, x = k := by
  simp [Near, sub_eq_zero]

theorem int_eq_of_abs_lt {k : ℤ} (h : |(k : ℝ)| < 1) : k = 0 := by
  rw [← Int.cast_abs] at h
  have : |k| < 1 := by exact_mod_cast h
  have := abs_lt.mp this
  omega

/-- Two accurate congruences with coprime multipliers fix one branch. -/
theorem coprime {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n)
    (h : Near (m * x) ε) (h' : Near (n * x) η)
    (hsmall : n * ε + m * η < 1) : Near x (ε / m) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := h'
  have he : (n : ℤ) * k - (m : ℤ) * l = 0 := by
    apply int_eq_of_abs_lt
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    rw [show (n : ℝ) * k - m * l =
      n * (k - m * x) + m * (n * x - l) by ring]
    refine lt_of_le_of_lt ((abs_add_le _ _).trans ?_) hsmall
    rw [abs_mul (n : ℝ), abs_mul (m : ℝ), abs_of_nonneg (Nat.cast_nonneg n),
      abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m), abs_sub_comm (k : ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  have hbez : (m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one, Nat.cast_one]
  let j := m.gcdA n * k + m.gcdB n * l
  have hmk : (m : ℤ) * j = k := by
    dsimp [j]
    linear_combination k * hbez - m.gcdB n * he
  refine ⟨j, ?_⟩
  rw [← hmk, Int.cast_mul, Int.cast_natCast, ← mul_sub, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)] at hk
  exact (le_div_iff₀' (by positivity : 0 < (m : ℝ))).mpr hk

end Near
end Chowla.Lift
