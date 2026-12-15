/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Layers
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cut-aligned admissibility and partitions for the restricted cylinder problem (pl:4117). -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The admissible crossings of the restricted cylinder problem are layered walks between cuts. -/
def IsCutCrossing (L : ℕ) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y) : Prop :=
  ∃ κ₀ κ₁ : ℤ, x.1 = κ₀ * L ∧ y.1 = κ₁ * L ∧ IsLayeredWalk L κ₀ κ₁ π

/-- The cut-aligned partition of the band of `q` layers from cut `κ` into `m` parts. -/
def cutPartition (L : ℕ) (κ : ℤ) (q m : ℕ) (j : ℕ) : ℤ := (κ + ((j * q / m : ℕ) : ℤ)) * L

/-- The partition has the prescribed endpoints and part lengths, with every part a whole
number of layers. -/
theorem cutPartition_spec (L : ℕ) (κ : ℤ) (q m : ℕ) (hm : 1 ≤ m) (hmq : m ≤ q) :
    cutPartition L κ q m 0 = κ * L ∧ cutPartition L κ q m m = κ * L + ((q * L : ℕ) : ℤ) ∧
    ∀ j < m,
      ((q * L : ℕ) : ℝ) / (2 * m) ≤
          ((cutPartition L κ q m (j + 1) - cutPartition L κ q m j : ℤ) : ℝ) ∧
        ((cutPartition L κ q m (j + 1) - cutPartition L κ q m j : ℤ) : ℝ) ≤
          2 * ((q * L : ℕ) : ℝ) / m ∧
        cutPartition L κ q m (j + 1) - cutPartition L κ q m j =
          (((((j + 1) * q / m : ℕ) - (j * q / m : ℕ)) * L : ℕ) : ℤ) := by
  have hmpos : 0 < m := hm
  refine ⟨by simp [cutPartition], ?_, ?_⟩
  · rw [cutPartition, Nat.mul_div_cancel_left _ hmpos, Nat.cast_mul, add_mul]
  · intro j _hj
    let a := j * q / m
    let b := (j + 1) * q / m
    have hab₁ : a + q / m ≤ b := by
      simpa only [a, b, Nat.add_mul, Nat.one_mul] using (Nat.div_add_div_le_add_div : j * q / m + q
      / m ≤ (j * q + q) / m)
    have hab₂ : b ≤ a + q / m + 1 := by
      simp only [a, b, Nat.add_mul, Nat.one_mul, Nat.add_div hmpos]
      split <;> omega
    have hab : a ≤ b := le_trans (Nat.le_add_right _ _) hab₁
    have hdiff : cutPartition L κ q m (j + 1) - cutPartition L κ q m j =
        (((b - a) * L : ℕ) : ℤ) := by
      change (κ + (b : ℤ)) * L - (κ + (a : ℤ)) * L = (((b - a) * L : ℕ) : ℤ)
      rw [Nat.cast_mul, Nat.cast_sub hab]
      ring
    have hfloor₁ : (1 : ℝ) ≤ (q / m : ℕ) := by
      exact_mod_cast (Nat.le_div_iff_mul_le hmpos).mpr (by simpa using hmq : 1 * m ≤ q)
    have hfloor₂ : ((q / m : ℕ) : ℝ) * m ≤ q := by
      exact_mod_cast Nat.div_mul_le_self q m
    have hfloor₃ : (q : ℝ) < (((q / m : ℕ) : ℝ) + 1) * m := by
      rw [add_mul, one_mul]
      exact_mod_cast (Nat.lt_div_mul_add hmpos : q < q / m * m + m)
    have hd₁ : ((q / m : ℕ) : ℝ) ≤ ((b - a : ℕ) : ℝ) := by
      exact_mod_cast (show q / m ≤ b - a by omega)
    have hd₂ : ((b - a : ℕ) : ℝ) ≤ ((q / m : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show b - a ≤ q / m + 1 by omega)
    have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
    have hlow : (q : ℝ) / (2 * m) ≤ ((b - a : ℕ) : ℝ) := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
    have hupp : ((b - a : ℕ) : ℝ) ≤ 2 * (q : ℝ) / m := by
      apply (le_div_iff₀ hmR).mpr
      nlinarith
    refine ⟨?_, ?_, hdiff⟩
    · rw [hdiff]
      push_cast
      calc
        (q : ℝ) * L / (2 * m) = (q / (2 * m)) * L := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hlow (Nat.cast_nonneg L)
    · rw [hdiff]
      push_cast
      calc
        ((b - a : ℕ) : ℝ) * L ≤ (2 * (q : ℝ) / m) * L :=
          mul_le_mul_of_nonneg_right hupp (Nat.cast_nonneg L)
        _ = _ := by ring

end FPPCurvature
