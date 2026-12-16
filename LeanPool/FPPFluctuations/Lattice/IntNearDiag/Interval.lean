/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The partition estimate for a nonnegative superadditive mean on a bounded
interval, following intrinsic.tex, lines 525–528.
-/

public section

namespace FPPLattice

private theorem int_nearDiag_repeat_le (f : ℝ → ℝ) {d r : ℝ}
    (hpos : 0 ≤ f 0)
    (hsuper : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ d → f s + f t ≤ f (s + t))
    (hr : 0 ≤ r) (n : ℕ) (hn : (n : ℝ) * r ≤ d) :
    (n : ℝ) * f r ≤ f ((n : ℝ) * r) := by
  induction n with
  | zero => simpa only [Nat.cast_zero, zero_mul] using hpos
  | succ n ih =>
    simp only [Nat.cast_succ, add_mul, one_mul] at hn ⊢
    have hn' : (n : ℝ) * r ≤ d := (le_add_of_nonneg_right hr).trans hn
    exact (add_le_add (ih hn') (le_rfl : f r ≤ f r)).trans
      (hsuper _ _ (by positivity) hr hn)

/-- Partition the interval into short increments and a nonnegative remainder. -/
theorem int_small_cost_of_superadditive_mean_on_interval (f : ℝ → ℝ) {d r : ℝ}
    (hpos : ∀ s : ℝ, 0 ≤ s → s ≤ d → 0 ≤ f s)
    (hsuper : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ d → f s + f t ≤ f (s + t))
    (hd : 0 < d) (hr : 0 < r) (hrd : r ≤ d / 2) :
    f r ≤ (2 * f d / d) * r := by
  let n := ⌊d / r⌋₊
  have hpieces : (n : ℝ) * r ≤ d :=
    (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg hd.le hr.le))
  have hnr : 0 ≤ (n : ℝ) * r := by positivity
  have hrem : 0 ≤ d - (n : ℝ) * r := sub_nonneg.mpr hpieces
  have hrem_le : d - (n : ℝ) * r ≤ d := sub_le_self _ hnr
  have hbound : (n : ℝ) * f r ≤ f d := calc
    _ ≤ f ((n : ℝ) * r) := int_nearDiag_repeat_le f (hpos 0 le_rfl hd.le) hsuper hr.le n hpieces
    _ ≤ f ((n : ℝ) * r) + f (d - (n : ℝ) * r) :=
      le_add_of_nonneg_right (hpos _ hrem hrem_le)
    _ ≤ f d := by
      have hsum : (n : ℝ) * r + (d - (n : ℝ) * r) = d := add_sub_cancel ..
      simpa only [hsum] using hsuper ((n : ℝ) * r) (d - (n : ℝ) * r) hnr hrem hsum.le
  have hn : d / (2 * r) ≤ (n : ℝ) := by
    have h₂ : 2 ≤ d / r := (le_div_iff₀ hr).mpr (by linarith only [hrd])
    have hfloor : d / r < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [mul_comm, div_mul_eq_div_div]
    linarith only [h₂, hfloor]
  have hmul := (mul_le_mul_of_nonneg_right hn (hpos r hr.le (by linarith only [hrd, hd]))).trans
    hbound
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * r)] at hmul
  calc
    f r ≤ f d * (2 * r) / d := (le_div_iff₀ hd).mpr ((mul_comm ..).trans_le hmul)
    _ = (2 * f d / d) * r := by ring

end FPPLattice
