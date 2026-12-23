/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Order.Real

/-!
# The limit of the essential lower envelope

For `f: ℝⁿ → EReal`, an open `Q` and a point `x`, the essential infimum of `f` on
`Q ∩ B(x, r)` is antitone in the radius, so it converges, as `r ↓ 0`, to its supremum over all
positive radii (`PLaplace.Positive.tendsto_ballInf_lowerRep`). The helper
`PLaplace.Positive.UT1_ballInf_antitone` records the antitonicity on `Set.Ioi 0`.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Positive

/-- The essential infimum of `f` on `Q ∩ B(x, r)` is antitone in `r > 0`. -/
theorem UT1_ballInf_antitone {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (f : (Fin n → ℝ) → EReal) (x : Fin n → ℝ) :
    Antitone (fun r : Set.Ioi (0 : ℝ) =>
      essInf f (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r))) := by
  intro r r' hrr'
  refine essInf_antitone_measure
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set _ ?_))
  intro y hy
  refine ⟨hy.1, ?_⟩
  change len (y - x) < (r' : ℝ)
  exact lt_of_lt_of_le (show len (y - x) < (r : ℝ) from hy.2) hrr'

/-- For any `f : ℝⁿ → EReal`, open `Q` and `x ∈ Q`, the essential infimum of `f` on `Q ∩ B(x, r)`
tends, as `r ↓ 0`, to the supremum of these essential infima over all positive radii. -/
theorem tendsto_ballInf_lowerRep {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (f : (Fin n → ℝ) → EReal) {x : Fin n → ℝ} (hx : x ∈ (Q : Set (Fin n → ℝ))) :
    Tendsto (fun r : ℝ =>
        essInf f (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r)))
      (𝓝[>] 0)
      (𝓝 (⨆ r : {r : ℝ // 0 < r},
        essInf f (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r.val)))) := by
  -- `hx` is not needed: the limit holds at every centre.
  have _ := hx
  have h := tendsto_atBot_iSup (UT1_ballInf_antitone Q f x)
  exact (tendsto_comp_coe_Ioi_atBot (f := fun r : ℝ =>
    essInf f (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r)))).1 h

end PLaplace.Positive

end
