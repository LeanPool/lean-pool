/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Cuts
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.WalkPoint
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.MetricGraph.Interpolation
import LeanPool.FPPFluctuations.AhlbergHoffman.R413.Travel.Lemma3

/-! # Occurrence positions as actual metric-graph points

These identities bind the
occurrence coding to the fractional metric-graph calibration.
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.Roads

theorem occurrenceFraction_nonneg (u : ℝ) : 0 ≤ u - (⌊u⌋ : ℤ) :=
  sub_nonneg.mpr (Int.floor_le u)

theorem occurrenceFraction_le_one (u : ℝ) : u - (⌊u⌋ : ℤ) ≤ 1 := by
  have hh := Int.lt_floor_add_one u
  linarith only [hh]

theorem walkPoint_mem_segment (p : ParametrizedWalk) (u : ℝ) :
    walkPoint p u ∈ segment ℝ (toPlane (p.val.1 ⌊u⌋)) (toPlane (p.val.1 (⌊u⌋ + 1))) := by
  have hh := lineMap_mem_segment ℝ (toPlane (p.val.1 ⌊u⌋)) (toPlane (p.val.1 (⌊u⌋ + 1)))
    (show u - (⌊u⌋ : ℤ) ∈ unitInterval from
      ⟨occurrenceFraction_nonneg u, occurrenceFraction_le_one u⟩)
  simpa only [AffineMap.lineMap_apply_module, walkPoint] using hh

/-- The walk's position at parameter `u`, represented as a metric-graph point. -/
def walkPointGraph (p : ParametrizedWalk) (u : ℝ) : MetricGraphPoint :=
  ⟨walkPoint p u, p.val.1 ⌊u⌋, p.val.1 (⌊u⌋ + 1), p.property.1 _, walkPoint_mem_segment p u⟩

theorem walkPoint_int (p : ParametrizedWalk) (i : ℤ) :
    walkPoint p i = toPlane (p.val.1 i) := by
  simp only [walkPoint, Int.floor_intCast, sub_self, sub_zero, one_smul, zero_smul, add_zero]

theorem walkPointGraph_int (p : ParametrizedWalk) (i : ℤ) :
    walkPointGraph p i = MetricGraph.vertex (p.val.1 i) := by
  apply Subtype.ext
  exact walkPoint_int p i

theorem walkPoint_reindex {p q : ParametrizedWalk} (k : ℤ) (z : ℤ × ℤ)
    (hpq : ∀ j : ℤ, p.val.1 (j + k) = q.val.1 j + z) (u : ℝ) :
    walkPoint p (u + k) = walkPoint q u + toPlane z := by
  have hf : u + (k : ℝ) - ((⌊u⌋ + k : ℤ) : ℝ) = u - (⌊u⌋ : ℤ) := by
    push_cast
    ring
  simp only [walkPoint, Int.floor_add_intCast, hf]
  rw [show ⌊u⌋ + k + 1 = (⌊u⌋ + 1) + k by omega, hpq, hpq,
    R413.toPlane_add, R413.toPlane_add, smul_add, smul_add]
  module

theorem cutPoint_translate {p q : ParametrizedWalk} (k i : ℤ) (z : ℤ × ℤ)
    (hv : ∀ j : ℤ, p.val.1 (j + k) = q.val.1 j + z)
    (hc : ∀ u : ℝ, p.val.2 (u + k) = q.val.2 u + i) (t : ℝ) :
    walkPoint p (cutParameter p (t + i)) = walkPoint q (cutParameter q t) + toPlane z := by
  rw [cutParameter_translate k i hc, walkPoint_reindex k z hv]

end AhlbergHoffman.Strict.Roads
