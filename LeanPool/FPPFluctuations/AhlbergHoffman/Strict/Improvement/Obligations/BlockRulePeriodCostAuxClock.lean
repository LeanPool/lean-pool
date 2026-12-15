/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WalkClockTrackingAux

/-!
# The nominal clock of a walk whose ends are near the selected levels is good (helpers for
`blockRule_periodCost`)

Source: Part V, Section 9.5. The nominal clock `walkClock g n t u w` of a walk `w` with at least one
edge, whose
end abscissae are within `E` of the levels `t < u` with `2 E < u - t` and `s ≤ u - t`, is continuous
and strictly increasing
from `t` to `u`. Unlike `walkClock_tracking` this needs no bound on the backward displacement of the
interior of the
walk: the running maximum of the abscissa is nondecreasing, and its total increase is positive
because the end abscissae are
separated. This is what the description of the output rule needs to select the localized block walk
over the default one.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement.BlockRulePeriodCostAux

open WalkClockTrackingAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- The clock of the block walk `w` between the levels `t, u` is a continuous strictly increasing
parametrization from `t`
to `u` (the condition `good` of the shared description of the output rule). -/
def ClockGood (g : RoadGeometry f) (n : ℕ+) (t u : ℤ) (w : AnyWalk) : Prop :=
  1 ≤ w.length ∧
    ContinuousOn (walkClock g n (t : ℝ) (u : ℝ) w) (Icc (0 : ℝ) (w.length : ℝ)) ∧
    StrictMonoOn (walkClock g n (t : ℝ) (u : ℝ) w) (Icc (0 : ℝ) (w.length : ℝ)) ∧
    walkClock g n (t : ℝ) (u : ℝ) w 0 = (t : ℝ) ∧ walkClock g n (t : ℝ) (u : ℝ) w (w.length : ℝ) =
    (u : ℝ)

theorem abscissa_zero (g : RoadGeometry f) (n : ℕ+) (w : AnyWalk) :
    abscissa g n w 0 = abCoord g ((1 / (n : ℝ)) • toPlane w.start) 0 := by
  simp [abscissa, Roads.interpolateSequence, AnyWalk.start]

theorem abscissa_length (g : RoadGeometry f) (n : ℕ+) (w : AnyWalk) :
    abscissa g n w (w.length : ℝ) = abCoord g ((1 / (n : ℝ)) • toPlane w.finish) 0 := by
  simp [abscissa, Roads.interpolateSequence, AnyWalk.finish, AnyWalk.length]

/-- The clock of a walk whose end abscissae are near the levels is good. -/
theorem clockGood_of_ends (g : RoadGeometry f) (n : ℕ+) (t u : ℤ) (w : AnyWalk) (E : ℝ)
    (hlen : 1 ≤ w.length) (hs : (g.s : ℝ) ≤ (u : ℝ) - t) (hE : 2 * E < (u : ℝ) - t)
    (h0 : |abCoord g ((1 / (n : ℝ)) • toPlane w.start) 0 - t| ≤ E)
    (h1 : |abCoord g ((1 / (n : ℝ)) • toPlane w.finish) 0 - u| ≤ E) :
    ClockGood g n t u w := by
  refine ⟨hlen, ?_⟩
  have hF : Continuous (abscissa g n w) := abscissa_continuous g n w
  have hL : (0 : ℝ) < (w.length : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hlen)
  have hs0 : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos
  have heq : clock (abscissa g n w) (w.length : ℝ) (t : ℝ) (u : ℝ) (g.s : ℝ) =
      walkClock g n (t : ℝ) (u : ℝ) w := by
    funext y
    exact clock_eq_walkClock g n w t u y
  rw [← heq]
  set F := abscissa g n w with hFdef
  set L : ℝ := (w.length : ℝ) with hLdef
  have hm := running_mono (L := L) hF
  have hz : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hl : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hm0 : running F 0 = F 0 := running_zero F
  have hFL : F L ≤ running F L :=
    le_csSup (isCompact_Icc.bddAbove_image hF.continuousOn) (mem_image_of_mem _ hl)
  have e0 := abs_le.mp (by rwa [hFdef, abscissa_zero] : |F 0 - t| ≤ E)
  have e1 := abs_le.mp (by rwa [hFdef, hLdef, abscissa_length] : |F L - u| ≤ E)
  have hD : 0 < running F L - running F 0 := by
    rw [hm0]
    linarith only [hFL, e0.2, e1.1, hE]
  have ha : 0 ≤ (u : ℝ) - t - g.s := by linarith only [hs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc := running_continuousOn (L := L) hF
    exact (continuousOn_const.add (continuousOn_const.mul
      ((hc.sub continuousOn_const).div_const _))).add
      (continuousOn_const.mul (continuousOn_id.div_const _))
  · intro x hx y hy hxy
    have hr := div_le_div_of_nonneg_right (sub_le_sub_right (hm hx hy hxy.le) (running F 0)) hD.le
    have hv := mul_lt_mul_of_pos_left ((div_lt_div_iff_of_pos_right hL).mpr hxy) hs0
    have hw := mul_le_mul_of_nonneg_left hr ha
    dsimp only [clock]
    linarith only [hv, hw]
  · simp only [clock, sub_self, zero_div, mul_zero, add_zero]
  · rw [clock, div_self hD.ne', div_self hL.ne']
    ring

end AhlbergHoffman.Strict.Improvement.BlockRulePeriodCostAux
