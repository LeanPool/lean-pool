/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import Mathlib.Tactic.Linarith

/-! The two comparison intervals from the window cut to the outer half-radius cuts. -/

public section

namespace FPPCurvature

open FPPLattice

/-- At either dyadically aligned window cut the two comparison intervals lie in the problem
and each has length at least a quarter of the radius. -/
theorem splice_comparison_cuts {L n s m : ℕ} (hL : 0 < (L : ℝ)) {r h : ℝ}
    (hr : 0 < r) (hrs : r = 2 * n * (L : ℝ)) (hhs : h * r = s * (L : ℝ))
    (hh' : h ≤ 1 / 4) (o : Site)
    (ho : 8 * r ≤ (o.1 : ℝ) * L) (hom : (o.1 : ℝ) * L + 8 * r ≤ m * (L : ℝ))
    {c : ℤ} (hc : c = (o.1 : ℤ) - s ∨ c = (o.1 : ℤ) + s) :
    let a : ℤ := (o.1 : ℤ) - n
    let e : ℤ := (o.1 : ℤ) + n
    0 ≤ a ∧ a ≤ c ∧ c ≤ e ∧ e ≤ m ∧
    |(((a - o.1 : ℤ) : ℝ) * L) / r| ≤ 1 ∧
    |(((c - o.1 : ℤ) : ℝ) * L) / r| ≤ h ∧
    |(((e - o.1 : ℤ) : ℝ) * L) / r| ≤ 1 ∧
    1 / 4 ≤ ((c - a : ℤ) : ℝ) * L / r ∧
    1 / 4 ≤ ((e - c : ℤ) : ℝ) * L / r := by
  dsimp only
  have ha : ((0 : ℝ) ≤ ((o.1 : ℝ) - n) * L) := by
    nlinarith only [ho, hrs, hr]
  have he : (((o.1 : ℝ) + n) * L ≤ m * (L : ℝ)) := by
    nlinarith only [hom, hrs, hr]
  have hn : (0 : ℝ) ≤ (n : ℝ) * L := by positivity
  have hc' : |(((c : ℝ) - o.1) * L)| = h * r := by
    rcases hc with rfl | rfl
    · push_cast
      rw [show ((o.1 : ℝ) - s - o.1) * L = -(s * (L : ℝ)) by ring,
        abs_neg, abs_of_nonneg (by positivity), hhs]
    · push_cast
      rw [show ((o.1 : ℝ) + s - o.1) * L = s * (L : ℝ) by ring,
        abs_of_nonneg (by positivity), hhs]
  have hinterval := abs_le.mp (hc'.le)
  have hquarter := mul_le_mul_of_nonneg_right hh' hr.le
  have hleft : r / 4 ≤ ((c : ℝ) - ((o.1 : ℝ) - n)) * L := by
    nlinarith only [hinterval.1, hquarter, hrs]
  have hright : r / 4 ≤ (((o.1 : ℝ) + n) - (c : ℝ)) * L := by
    nlinarith only [hinterval.2, hquarter, hrs]
  have ha' : (0 : ℝ) ≤ (o.1 : ℝ) - n := nonneg_of_mul_nonneg_left ha hL
  have he' : (o.1 : ℝ) + n ≤ m := le_of_mul_le_mul_right he hL
  have hl' : (o.1 : ℝ) - n ≤ c :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ r / 4).trans hleft) hL)
  have hr' : (c : ℝ) ≤ (o.1 : ℝ) + n :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ r / 4).trans hright) hL)
  refine ⟨by exact_mod_cast ha', by exact_mod_cast hl', by exact_mod_cast hr',
    by exact_mod_cast he', ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
    push_cast
    rw [show ((o.1 : ℝ) - n - o.1) * L = -(n * (L : ℝ)) by ring, abs_neg, abs_of_nonneg hn]
    nlinarith only [hrs, hn]
  · rw [abs_div, abs_of_pos hr, div_le_iff₀ hr, Int.cast_sub, Int.cast_natCast, hc']
  · rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
    push_cast
    rw [show ((o.1 : ℝ) + n - o.1) * L = n * (L : ℝ) by ring, abs_of_nonneg hn]
    nlinarith only [hrs, hn]
  · rw [le_div_iff₀ hr]
    push_cast
    linarith only [hleft]
  · rw [le_div_iff₀ hr]
    push_cast
    linarith only [hright]

end FPPCurvature
