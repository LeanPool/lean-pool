/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
import LeanPool.FPPFluctuations.Lattice.ApGeom.Width
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Characterization of the symmetric transverse width

The slope-coordinate solution at level `Q/n` gives the physical width by
multiplication by `n`. Convexity at the origin rules out any larger candidate
at a positive level.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

theorem scWidth_unique (μ : PtNorm 1) {n Q : ℝ} (hn : 0 < n) (hQ : 0 < Q) (t w : ℝ)
    (hw : 0 < w) (h : n * secondDiff μ t (w / n) = Q) : w = scWidth μ n t Q := by
  suffices hg : IsGreatest {v : ℝ | 0 < v ∧ n * secondDiff μ t (v / n) ≤ Q} w from
    hg.csSup_eq.symm
  refine ⟨⟨hw, h.le⟩, ?_⟩
  intro v hv
  change 0 < v ∧ n * secondDiff μ t (v / n) ≤ Q at hv
  by_contra! hlt
  have hr : 1 < v / w := (lt_div_iff₀ hw).2 (by simpa only [one_mul] using hlt)
  have hc := secondDiff_div_le μ t (div_nonneg hv.1.le hn.le) hr.le
  rw [show v / n / (v / w) = w / n by field_simp [hv.1.ne', hw.ne', hn.ne']] at hc
  have hc' := mul_le_mul_of_nonneg_left
    ((le_div_iff₀ (zero_lt_one.trans hr)).mp hc) hn.le
  rw [← mul_assoc, h] at hc'
  have hstrict : Q < Q * (v / w) := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hr hQ
  exact hstrict.not_ge (hc'.trans hv.2)

theorem scWidth_spec (μ : PtNorm 1) {n Q : ℝ} (hn : 0 < n) (hQ : 0 < Q) (t : ℝ) :
    0 < scWidth μ n t Q ∧ n * secondDiff μ t (scWidth μ n t Q / n) = Q := by
  let u := symWidth μ t (Q / n)
  obtain ⟨hu, heq⟩ := symWidth_spec μ t (div_pos hQ hn)
  have hw : 0 < n * u := mul_pos hn hu
  have hroot : n * secondDiff μ t (n * u / n) = Q := by
    rw [mul_comm n u, mul_div_cancel_right₀ _ hn.ne']
    rw [show secondDiff μ t u = Q / n from heq, mul_div_cancel₀ _ hn.ne']
  rw [← scWidth_unique μ hn hQ t _ hw hroot]
  exact ⟨hw, hroot⟩

end FPPLattice

end
