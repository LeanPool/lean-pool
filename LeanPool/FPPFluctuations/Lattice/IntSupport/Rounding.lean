/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import Mathlib.Algebra.Order.Round
import LeanPool.FPPFluctuations.Lattice.IntSupport.Geometry
import LeanPool.FPPFluctuations.Lattice.IntCuts.Scales
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-! Rounding multiplicities, individual displacements, and the total duration. -/

public section

namespace FPPLattice

private theorem int_support_abs_weighted_error (a b d e : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a * d + b * e| ≤ |d| + |e| := by
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  simpa only [one_mul] using
    add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg d))
      (mul_le_mul_of_nonneg_right hb (abs_nonneg e))

theorem int_support_round_counts (a b d e c f D : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hzero : a * d + b * e = 0) (hneg : a * c + b * f < 0) :
    ∃ A B : ℕ, |(A : ℝ) * d + (B : ℝ) * e| ≤ |d| + |e| ∧
      (A : ℝ) * c + (B : ℝ) * f + D ≤ -3 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((|c| + |f| + D + 3) / (-(a * c + b * f)))
  let A := ⌊(N : ℝ) * a⌋₊
  let B := ⌊(N : ℝ) * b⌋₊
  have hfloor (x : ℝ) (hx : 0 ≤ x) : |(⌊x⌋₊ : ℝ) - x| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith only [Nat.lt_floor_add_one x],
      by linarith only [Nat.floor_le hx]⟩
  have hA := hfloor ((N : ℝ) * a) (mul_nonneg (Nat.cast_nonneg _) ha)
  have hB := hfloor ((N : ℝ) * b) (mul_nonneg (Nat.cast_nonneg _) hb)
  change |(A : ℝ) - N * a| ≤ 1 at hA
  change |(B : ℝ) - N * b| ≤ 1 at hB
  refine ⟨A, B, ?_, ?_⟩
  · have he := int_support_abs_weighted_error _ _ d e hA hB
    have hh : ((A : ℝ) - N * a) * d + ((B : ℝ) - N * b) * e =
        (A : ℝ) * d + (B : ℝ) * e - (N : ℝ) * (a * d + b * e) := by ring
    rwa [hh, hzero, mul_zero, sub_zero] at he
  · have he := (le_abs_self _).trans (int_support_abs_weighted_error _ _ c f hA hB)
    rw [div_lt_iff₀ (neg_pos.mpr hneg)] at hN
    linarith only [he, hN]

private theorem int_support_round_step (m : ℕ) (t w d : ℝ) :
    |(round ((m : ℝ) * t + d * w) : ℝ) - (t * m + d * w)| ≤ 1 / 2 := by
  rw [mul_comm t, abs_sub_comm]
  exact abs_sub_round _

/-- At fixed multiplicities the correction swallows the bounded floor and rounding errors. -/
theorem int_support_correction_geometry
    (n A B : ℕ) (hn : A + B + 1 ≤ n) (h₁ h₂ : ℚ) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (H : ℚ) (D U t w d e : ℝ) (hD : 0 ≤ D) (_hU : 0 < U)
    (hH : max (D + 1) ((D + 1) * U) + 2 ≤ (H : ℝ))
    (ht : |t| ≤ 1) (hw : (A : ℝ) + B + 1 ≤ w) (hwn : w ≤ U * n)
    (hdisp : |(A : ℝ) * d + (B : ℝ) * e| ≤ D) :
    let m₁ := intDuration h₁ n
    let m₂ := intDuration h₂ n
    let N := intDuration ((A : ℚ) * h₁ + (B : ℚ) * h₂ + H) n
    let a := A * m₁ + B * m₂
    let m := N - a
    let k := round ((N : ℝ) * t) -
      ((A : ℤ) * round ((m₁ : ℝ) * t + d * w) + (B : ℤ) * round ((m₂ : ℝ) * t + e * w))
    a + m = N ∧ 1 ≤ m ∧ |((k : ℝ) - t * m) / w| ≤ (m : ℝ) / n ∧
      (m : ℝ) / n ≤ (H : ℝ) + 1 ∧ |(k : ℝ) / m| ≤ 2 := by
  intro m₁ m₂ N a m k
  have hnR : (A : ℝ) + B + 1 ≤ n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by
    linarith only [hnR, Nat.cast_nonneg (α := ℝ) A, Nat.cast_nonneg (α := ℝ) B]
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hw₀ : 0 < w := by linarith only [hw, Nat.cast_nonneg (α := ℝ) A, Nat.cast_nonneg (α := ℝ) B]
  have hHD : D + 1 + 2 ≤ (H : ℝ) := (add_le_add (le_max_left (D + 1) ((D + 1) * U)) (le_refl
    2)).trans hH
  have hHU : (D + 1) * U + 2 ≤ (H : ℝ) := (add_le_add (le_max_right (D + 1) ((D + 1) * U)) (le_refl
    2)).trans hH
  have hH₁ : 3 ≤ (H : ℝ) := by linarith only [hHD, hD]
  have hH₀ : 0 ≤ H := by exact_mod_cast (show (0 : ℝ) ≤ H by linarith only [hH₁])
  obtain ⟨hm₁, hm₁'⟩ := int_support_duration_bounds hh₁ n
  obtain ⟨hm₂, hm₂'⟩ := int_support_duration_bounds hh₂ n
  have hT : 0 ≤ (A : ℚ) * h₁ + (B : ℚ) * h₂ + H := by positivity
  obtain ⟨hN, hN'⟩ := int_support_duration_bounds hT n
  push_cast at hN hN'
  have ha : (a : ℝ) = (A : ℝ) * m₁ + (B : ℝ) * m₂ := by simp only [a, Nat.cast_add, Nat.cast_mul]
  have hlower : (H : ℝ) * n - 1 < (N : ℝ) - a := by
    rw [ha]
    nlinarith only [hN', mul_le_mul_of_nonneg_left hm₁ (Nat.cast_nonneg (α := ℝ) A),
      mul_le_mul_of_nonneg_left hm₂ (Nat.cast_nonneg (α := ℝ) B)]
  have hupper : (N : ℝ) - a ≤ (H : ℝ) * n + ((A : ℝ) + B) := by
    rw [ha]
    nlinarith only [hN, mul_le_mul_of_nonneg_left hm₁'.le (Nat.cast_nonneg (α := ℝ) A),
      mul_le_mul_of_nonneg_left hm₂'.le (Nat.cast_nonneg (α := ℝ) B)]
  have haN : a ≤ N := by
    have haN' : (a : ℝ) ≤ N := by
      nlinarith only [hlower, mul_le_mul_of_nonneg_right hH₁ hn₀.le, hn₁]
    exact_mod_cast haN'
  have hmR : (m : ℝ) = (N : ℝ) - a := Nat.cast_sub haN
  have hm₀ : (1 : ℝ) ≤ m := by
    rw [hmR]
    nlinarith only [hlower, mul_le_mul_of_nonneg_right hH₁ hn₀.le, hn₁]
  have hrL : (H : ℝ) - 1 ≤ (m : ℝ) / n := by
    rw [le_div_iff₀ hn₀, hmR]
    nlinarith only [hlower, hn₁]
  have hrU : (m : ℝ) / n ≤ (H : ℝ) + 1 := by
    rw [div_le_iff₀ hn₀, hmR]
    nlinarith only [hupper, hnR]
  let err₀ := (round ((N : ℝ) * t) : ℝ) - t * N
  let err₁ := (round ((m₁ : ℝ) * t + d * w) : ℝ) - (t * m₁ + d * w)
  let err₂ := (round ((m₂ : ℝ) * t + e * w) : ℝ) - (t * m₂ + e * w)
  have herr₀ : |err₀| ≤ 1 / 2 := intCut_round_error N t
  have herr₁ : |err₁| ≤ 1 / 2 := int_support_round_step m₁ t w d
  have herr₂ : |err₂| ≤ 1 / 2 := int_support_round_step m₂ t w e
  have hk : (k : ℝ) - t * m =
      (err₀ - ((A : ℝ) * err₁ + (B : ℝ) * err₂)) -
        ((A : ℝ) * d + (B : ℝ) * e) * w := by
    dsimp only [k, err₀, err₁, err₂]
    rw [hmR, ha]
    push_cast
    ring
  have herr : |err₀ - ((A : ℝ) * err₁ + (B : ℝ) * err₂)| ≤ w := by
    refine (abs_sub _ _).trans ?_
    have he := abs_add_le ((A : ℝ) * err₁) ((B : ℝ) * err₂)
    rw [abs_mul (A : ℝ) err₁, abs_mul (B : ℝ) err₂,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) A), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) B)] at he
    linarith only [he, herr₀, mul_le_mul_of_nonneg_left herr₁ (Nat.cast_nonneg (α := ℝ) A),
      mul_le_mul_of_nonneg_left herr₂ (Nat.cast_nonneg (α := ℝ) B), hw, hw₀.le]
  have hkbound : |(k : ℝ) - t * m| ≤ (D + 1) * w := by
    rw [hk]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hw₀]
    linarith only [herr, mul_le_mul_of_nonneg_right hdisp hw₀.le]
  refine ⟨Nat.add_sub_of_le haN, by exact_mod_cast hm₀, ?_, hrU, ?_⟩
  · rw [abs_div, abs_of_pos hw₀, div_le_iff₀ hw₀]
    exact hkbound.trans (mul_le_mul_of_nonneg_right (by linarith only [hrL, hHD]) hw₀.le)
  · have hkw : |(k : ℝ) - t * m| ≤ m := by
      have hh := (le_div_iff₀ hn₀).1 (show (D + 1) * U ≤ (m : ℝ) / n by linarith only [hrL, hHU])
      have hw' := mul_le_mul_of_nonneg_left hwn (show 0 ≤ D + 1 by linarith only [hD])
      nlinarith only [hkbound, hh, hw']
    have htm : |t * (m : ℝ)| ≤ m := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg m)
    have hsum := (abs_add_le ((k : ℝ) - t * m) (t * m)).trans (add_le_add hkw htm)
    rw [sub_add_cancel] at hsum
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le hm₀), div_le_iff₀ (zero_lt_one.trans_le hm₀)]
    linarith only [hsum]

end FPPLattice

end
