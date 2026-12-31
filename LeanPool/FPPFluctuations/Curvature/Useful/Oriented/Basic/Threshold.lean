/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Order.SuccPred.Int
import Mathlib.LinearAlgebra.Matrix.Rank
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb
public import LeanPool.FPPFluctuations.Frozen.Curvature.Defs.OrientedCriticalProb
import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.Percolation.HalfLeBondCriticalProb
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Critical
import Mathlib.MeasureTheory.Measure.Continuity
import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.Basic.Arms

/-!
# The oriented bond threshold on the planar lattice

The critical probability used in hypothesis (U) of the pinned planar draft
(pl:115–125) is defined as the supremum of the zero set of the oriented
percolation probability. The oriented probability is increasing in the bond
parameter and is bounded above by its ordinary counterpart. The latter
comparison gives the lower threshold bound from Harris's theorem. The role of
this threshold in the useful-law hypothesis is also recorded in Jacquet,
`refs/jacquet-2310.04091/src/main.tex:318–325`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open CurvatureVariance CurvatureVariance.Infra.Percolation

namespace FPPCurvature

/-- Raising the bond parameter increases the probability of infinite oriented reachability. -/
theorem monotone_orientedPercolationProb : Monotone orientedPercolationProb := by
  intro p q hpq
  rw [Oriented.orientedPercolationProb_eq, Oriented.orientedPercolationProb_eq]
  have hlim : Tendsto (fun n => percolation (latticeGraph 1) q (Oriented.orientedArm 0 n)) atTop
      (𝓝 (percolation (latticeGraph 1) q (⋂ n, Oriented.orientedArm 0 n))) :=
    tendsto_measure_iInter_atTop
      (fun n => (Oriented.measurableSet_orientedArm 0 n).nullMeasurableSet)
      (Oriented.antitone_orientedArm 0) ⟨0, measure_ne_top _ _⟩
  refine ge_of_tendsto' hlim fun n => ?_
  calc
    percolation (latticeGraph 1) p (⋂ m, Oriented.orientedArm 0 m)
        ≤ percolation (latticeGraph 1) p (Oriented.orientedArm 0 n) :=
      measure_mono (Set.iInter_subset _ n)
    _ ≤ percolation (latticeGraph 1) q (Oriented.orientedArm 0 n) :=
      Oriented.monotone_percolation_orientedArm 0 n hpq

/-- Every vertex reached by open oriented steps belongs to the ordinary open cluster. -/
private theorem oriented_reachable_of_reflTransGen (S : Set (Edge 1)) {x y : Vertex 1}
    (h : Relation.ReflTransGen (orientedOpenStep S) x y) :
    (CurvatureVariance.openGraph 1 S).Reachable x y := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ hs ih => exact ih.trans hs.2.reachable

/-- Oriented percolation has probability at most that of ordinary percolation. -/
theorem orientedPercolationProb_le_percolationProb (p : unitInterval) :
    orientedPercolationProb p ≤ CurvatureVariance.percolationProb 1 p := by
  unfold orientedPercolationProb CurvatureVariance.percolationProb
  apply measure_mono
  intro S h
  have hsub :
      {x | Relation.ReflTransGen (orientedOpenStep S) 0 x} ⊆
        {x | (CurvatureVariance.openGraph 1 S).Reachable 0 x} :=
    fun _ hy => oriented_reachable_of_reflTransGen S hy
  exact h.mono hsub

/-!
## Supremum of the zero set

For a parameter strictly below the supremum, there is a larger parameter at
which the probability vanishes. Monotonicity carries that equality down.
The inclusion of the ordinary zero set in the oriented zero set then compares
their suprema.
-/

/-- The probability of infinite oriented reachability vanishes below the oriented threshold. -/
theorem orientedPercolationProb_eq_zero_of_lt {p : unitInterval}
    (hp : (p : ℝ) < orientedCriticalProb) : orientedPercolationProb p = 0 := by
  let Z : Set unitInterval := {q | orientedPercolationProb q = 0}
  change (p : ℝ) < sSup (Subtype.val '' Z) at hp
  have hne : (Subtype.val '' Z).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty] at hp
    exact (not_lt_of_ge p.property.1) hp
  obtain ⟨_, ⟨q, hq, rfl⟩, hpq⟩ := exists_lt_of_lt_csSup hne hp
  have hle : orientedPercolationProb p ≤ orientedPercolationProb q :=
    monotone_orientedPercolationProb hpq.le
  exact le_antisymm (hle.trans_eq hq) bot_le

/-- The oriented threshold is at most one. -/
theorem orientedCriticalProb_le_one : orientedCriticalProb ≤ 1 :=
  sSup_image_val_le_one _

/-- The zero set for ordinary percolation is contained in the zero set for oriented percolation. -/
private theorem oriented_zero_sets_mono :
    {p : unitInterval | CurvatureVariance.percolationProb 1 p = 0} ⊆
      {p : unitInterval | orientedPercolationProb p = 0} := by
  intro p hp
  have hle : orientedPercolationProb p ≤ CurvatureVariance.percolationProb 1 p :=
    orientedPercolationProb_le_percolationProb p
  exact le_antisymm (hle.trans_eq hp) bot_le

/-- The ordinary planar bond threshold is at most the oriented threshold. -/
theorem bondCriticalProb_le_orientedCriticalProb : bondCriticalProb 1 ≤ orientedCriticalProb := by
  let ordinaryZeros : Set unitInterval := {p | CurvatureVariance.percolationProb 1 p = 0}
  let orientedZeros : Set unitInterval := {p | orientedPercolationProb p = 0}
  change sSup (Subtype.val '' ordinaryZeros) ≤ sSup (Subtype.val '' orientedZeros)
  by_cases h : (Subtype.val '' ordinaryZeros).Nonempty
  · have hincl : Subtype.val '' ordinaryZeros ⊆ Subtype.val '' orientedZeros :=
      Set.image_mono oriented_zero_sets_mono
    exact csSup_le_csSup (bddAbove_image_val orientedZeros) h hincl
  · have hempty : Subtype.val '' ordinaryZeros = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp h
    rw [hempty, Real.sSup_empty]
    exact sSup_image_val_nonneg orientedZeros

/-- Harris's lower bound also holds for the oriented threshold. -/
theorem half_le_orientedCriticalProb : (1 / 2 : ℝ) ≤ orientedCriticalProb :=
  AhlbergHoffman.Strict.half_le_bondCriticalProb.trans bondCriticalProb_le_orientedCriticalProb

end FPPCurvature

end
