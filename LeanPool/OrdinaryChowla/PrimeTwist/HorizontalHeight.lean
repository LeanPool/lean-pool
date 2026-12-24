/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.PhysicalPower

/-!
# Recovering all horizontal coefficients

The horizontal logarithmic approximation itself bounds the physical
coordinate polynomials. No external coefficient estimates are required.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α : Type*} {W : α → ℝ} {N A b : ℕ} {Y K h x : ℝ}
  {v : ℕ → α → ℝ}

/-- Cost of recovering a coefficient of one horizontal polynomial. -/
def horizontalCost (N : ℕ) :=
  windowCost N ^ 2 * 5 * (((N : ℝ) + 1) * (N + 2 : ℝ)) ^ N

theorem horizontal_height (N : ℕ) (hY : 1 ≤ Y) (hc : horizontalCost N ≤ Y) (b : ℕ) :
    remoteCost N ((N : ℝ) + 2 * Y ^ 2) (5 * Y ^ b) ≤ Y ^ physicalPower N b := by
  have hy := zero_lt_one.trans_le hY
  have hw := windowCost_pos N
  have hz : (N : ℝ) + 2 * Y ^ 2 ≤ ((N : ℝ) + 2) * Y ^ 2 := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hY)) le_rfl
  calc
    _ ≤ windowCost N * (windowCost N * (5 * Y ^ b) *
        (((N : ℝ) + 1) * (((N : ℝ) + 2) * Y ^ 2)) ^ N) := by
      unfold remoteCost
      gcongr
    _ = horizontalCost N * Y ^ (b + 2 * N) := by
      unfold horizontalCost
      rw [pow_add, pow_mul, ← mul_assoc ((N : ℝ) + 1), mul_pow]
      ring
    _ ≤ Y * Y ^ (b + 2 * N) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hY (by unfold physicalPower; omega)

theorem HorizontalControl.coeff (hv : HorizontalControl W N A K h Y x v)
    (hY : 12 ≤ Y) (hc : horizontalCost N ≤ Y) (hx : Y ≤ x) (hx' : x ≤ 2 * Y)
    (hh : 1 ≤ h) (hh' : h ≤ Y) (hK : K ≤ Y ^ b) (hA : 1 ≤ A)
    (hW : ∀ t, |W t| ≤ Y ^ b) {i : ℕ} (hi : i ≤ N) (t : α) :
    |v i t| ≤ Y ^ physicalPower N b := by
  have hy : 1 ≤ Y := by linarith
  have hY₀ := zero_lt_one.trans_le hy
  have hh₀ := zero_lt_one.trans_le hh
  have hx₀ := hY₀.trans_le hx
  let z := fun j => v j t
  have he : ∀ s : ℝ, |s - h * x| ≤ h →
      |coeffEval N z (1 * s) - coeffEval N 0 (1 * s) - rightEval N 0 s| ≤ 5 * Y ^ b := by
    intro s hs
    have hm := hv.opposite hA hY hx hh₀ hW (hs.trans (by linarith)) t
    have hm' := hm.trans (show K + 4 * Y ^ b ≤ 5 * Y ^ b by linarith)
    simpa [vectorEval, coeffEval, rightEval, z] using hm'
  have hcenter : (N : ℝ) + |h * x| ≤ (N : ℝ) + 2 * Y ^ 2 := by
    rw [abs_of_pos (by positivity : 0 < h * x)]
    exact add_le_add le_rfl ((mul_le_mul hh' hx' hx₀.le hY₀.le).trans (le_of_eq (by ring)))
  have he' := centralDiff_bound (p := 1) (q := 1) (D := 0) (w := 0) (z := z)
    (H := 5 * Y ^ b) (by positivity) hh (by simpa using he) hcenter
    (by nlinarith [Nat.cast_nonneg (α := ℝ) N]) hi
  simpa [z] using he'.trans (horizontal_height N hy hc b)

end Chowla.PrimeTwist.Spectrum
