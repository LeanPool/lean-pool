/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Replace
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionPricing
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Indices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Entering the crossing bounds with the endpoints before and after the option displacement. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

theorem repair_crossing_offsets {t : ℝ} {L d n : ℕ} {κ : OptionKind}
    (hκ : κ.IsExtAdmissible n) (y w : ℤ) :
    |(w : ℝ) - y - t * L| ≤
      |(w : ℝ) + (boolShift d κ.dispNext : ℤ) - (y - (boolShift d κ.dispCut : ℤ)) - t * L| + d ∧
    |(w : ℝ) + (boolShift d κ.dispNext : ℤ) - (y - (boolShift d κ.dispCut : ℤ)) - t * L| ≤
      |(w : ℝ) - y - t * L| + d := by
  let s := ((boolShift d κ.dispCut + boolShift d κ.dispNext : ℤ) : ℝ)
  let r := (w : ℝ) - y - t * L
  have he : (w : ℝ) + (boolShift d κ.dispNext : ℤ) - (y - (boolShift d κ.dispCut : ℤ)) - t * L =
      r + s := by simp only [s, r, Int.cast_add]; ring
  rw [he]
  have hs : |s| ≤ d := repair_abs_kind_shift_le hκ
  have hl := abs_sub_le (r + s) 0 s
  simp only [sub_zero, add_sub_cancel_right, zero_sub, abs_neg] at hl
  exact ⟨hl.trans (add_le_add_right hs _), (abs_add_le r s).trans (add_le_add_right hs _)⟩

/-- The layer estimate locates both crossing entrances and bounds the offsets of both exits. -/
theorem repair_middle_endpoints {t : ℝ} {L d m i n : ℕ} {κ : OptionKind}
    (hκ : κ.IsExtAdmissible n) (W : OptionWalk L d m i κ) {H R : ℝ}
    (hpre : ∀ z ∈ W.pre.support, |(z.2 0 : ℝ)| ≤ H)
    (hmid : ∀ z ∈ W.mid.support, |(z.2 0 : ℝ)| ≤ H)
    (hmotion : ∀ z ∈ W.mid.support,
      |lineOffset t 0 (z - cutSite L i (W.y₁ - boolShift d κ.dispCut))| ≤ R) :
    |(W.y₁ : ℝ)| ≤ H ∧ |((W.y₁ - boolShift d κ.dispCut : ℤ) : ℝ)| ≤ H ∧
      |(W.y₂ : ℝ) - (W.y₁ - boolShift d κ.dispCut : ℤ) - t * L| ≤ R ∧
      |((W.y₂ - boolShift d κ.dispNext : ℤ) : ℝ) - W.y₁ - t * L| ≤ R + d := by
  have hy : |(W.y₁ : ℝ)| ≤ H := hpre _ W.pre.end_mem_support
  have hy' : |((W.y₁ - boolShift d κ.dispCut : ℤ) : ℝ)| ≤ H := hmid _ W.mid.start_mem_support
  have hmid' := hmotion _ W.mid.end_mem_support
  rw [repair_lineOffset_crossing] at hmid'
  refine ⟨hy, hy', hmid', ?_⟩
  have hcmp := (repair_crossing_offsets (t := t) (L := L) (d := d) hκ W.y₁
    (W.y₂ - boolShift d κ.dispNext)).1
  apply hcmp.trans
  simp only [Int.cast_sub, sub_add_cancel]
  simpa only [Int.cast_sub] using add_le_add_left hmid' (d : ℝ)

end FPPCurvature
