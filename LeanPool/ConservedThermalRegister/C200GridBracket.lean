/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ExpBracket

/-! # Directed dyadic squaring for the original Gaussian preprocessing loop -/

@[expose] public section

namespace C200.Coding.Resource
private theorem lower_nat (s a : ℕ) (hs : 0 < s) :
    squareLow s a * s ≤ a * a ∧ a * a ≤ squareLow s a * s + s := by
  have e := Nat.mod_add_div (a * a) s
  have r := Nat.mod_lt (a * a) hs
  unfold squareLow
  rw [Nat.mul_comm s] at e
  omega
private theorem upper_nat (s b : ℕ) (hs : 0 < s) (hb : b ≤ s) :
    b * b ≤ squareUp s b * s ∧ squareUp s b * s ≤ b * b + s := by
  let t := b * b + s - 1
  have e := Nat.mod_add_div t s
  have r := Nat.mod_lt t hs
  rw [Nat.mul_comm s] at e
  have z : t + 1 = b * b + s := by dsimp [t]; omega
  change b * b ≤ min s (t / s) * s ∧ min s (t / s) * s ≤ b * b + s
  rw [min_mul]
  exact ⟨le_min (Nat.mul_le_mul hb hb) (by omega), (min_le_right ..).trans (by omega)⟩
/-- One exact directed integer squaring retains the real enclosed value x² and turns
an integer-grid endpoint gap B−A into at most 2(B−A)+2 grid units. -/
theorem directed_square {s a b : ℕ} (hs : 0 < s) (hb : b ≤ s) {x : ℝ}
    (hx : 0 ≤ x) (_ux : x ≤ 1) (lo : (a : ℝ) ≤ s * x) (hi : (s : ℝ) * x ≤ b) :
    (squareLow s a : ℝ) ≤ s * (x * x) ∧ (s : ℝ) * (x * x) ≤ squareUp s b ∧
    (squareUp s b : ℝ) - (squareLow s a : ℝ) ≤ 2 * ((b : ℝ) - a) + 2 := by
  have sp : (0 : ℝ) < s := by exact_mod_cast hs
  have ab : a ≤ b := by exact_mod_cast lo.trans hi
  have bl : (b : ℝ) ≤ s := by exact_mod_cast hb
  have al : (a : ℝ) ≤ s := by exact_mod_cast ab.trans hb
  have l := lower_nat s a hs
  have h := upper_nat s b hs hb
  have l0 : (squareLow s a : ℝ) * s ≤ (a : ℝ) * a := by exact_mod_cast l.1
  have l1 : (a : ℝ) * a ≤ (squareLow s a : ℝ) * s + s := by exact_mod_cast l.2
  have h0 : (b : ℝ) * b ≤ (squareUp s b : ℝ) * s := by exact_mod_cast h.1
  have h1 : (squareUp s b : ℝ) * s ≤ (b : ℝ) * b + s := by exact_mod_cast h.2
  constructor
  · apply (le_of_mul_le_mul_right _ sp)
    calc
      (squareLow s a : ℝ) * s ≤ a * (a : ℝ) := l0
      _ ≤ (s * x) * (s * x) := mul_self_le_mul_self (Nat.cast_nonneg _) lo
      _ = _ := by ring
  constructor
  · apply (le_of_mul_le_mul_right _ sp)
    calc
      (s : ℝ) * (x * x) * s = (s * x) * (s * x) := by ring
      _ ≤ b * (b : ℝ) := mul_self_le_mul_self (mul_nonneg sp.le hx) hi
      _ ≤ _ := h0
  · apply (le_of_mul_le_mul_right _ sp)
    have t := mul_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ b by exact_mod_cast ab))
      (sub_nonneg.mpr (add_le_add bl al))
    nlinarith
/-- Iterating the very same fixed-grid operations preserves exp(-y) through range
restoration and produces at most 2^r (B−A+2)−2 units of width. -/
theorem directed_restore {s a b : ℕ} (hs : 0 < s) (hb : b ≤ s) {x : ℝ} (hx : 0 ≤ x) (ux : x ≤ 1)
    (lo : (a : ℝ) ≤ s * x) (hi : (s : ℝ) * x ≤ b) (r : ℕ) :
    (((squareLow s)^[r] a : ℕ) : ℝ) ≤ s * x ^ (2 ^ r) ∧
    (s : ℝ) * x ^ (2 ^ r) ≤ ((squareUp s)^[r] b : ℕ) ∧
    (((squareUp s)^[r] b : ℕ) : ℝ) - ((squareLow s)^[r] a : ℕ) ≤ (2 : ℝ) ^ r * ((b : ℝ) - a + 2) -
      2 := by
  induction r with
  | zero => simpa using And.intro lo (And.intro hi (le_refl ((b : ℝ) - a)))
  | succ r ih =>
    have hbb := ((iter_square_fixed_storage (a := 0) (Nat.zero_le s) hb r).2)
    obtain ⟨l, h, d⟩ := directed_square hs hbb (pow_nonneg hx _) (pow_le_one₀ hx ux) ih.1 ih.2.1
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ, pow_mul, pow_two]
    exact ⟨l, h, by rw [pow_succ]; nlinarith [ih.2.2]⟩
end C200.Coding.Resource
