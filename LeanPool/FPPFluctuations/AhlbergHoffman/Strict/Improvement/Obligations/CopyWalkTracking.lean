/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrepareLaw
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrepareTrackingAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTrackingAux

/-!
# Tracking of a prepared copy (Part V, Lemmas 4.1 and 4.4)

Source: Part V, Section 3.2 ("Formula (3.3) applies to the prepared road in the physical product"),
Part V, Definition 3.2 (tracking in
the definition of a road) and Part V, Section 4.1 ("In their respective strips of width `2δ`, the
road portions … "). Almost surely in a world, the
walk of a prepared copy stays, at every occurrence coordinate, within the oblique-norm distance `r =
s/1000` of the
point of its nominal line at its nominal clock: `‖g.frame (walkPoint/n - shift/n - clock • d)‖ ≤ r`,
`d` the direction of
the copy. Proof (about 150 lines): the input of the copy rule is the lattice translate by `c.shift`
of the prepared input
(`mixConfig`, label privates); the prepared input has the law `P ⊗ Π U.law` (`prepare_law`), this
law is invariant
under lattice translation (`Bridge.measurePreserving_edgeShift`, `U.law_shift`), so
`AdmissibleRoad.tracking` holds almost
surely for the translated input; translating the walk by `c.shift` moves `walkPoint` by `toPlane
c.shift`.
Used by `crossingVertex_spec` and `windowInBox`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The walk of a prepared copy tracks its nominal line almost surely (Part V, Section 3.2 and
Definition 3.2).
-/
theorem copyWalk_tracking
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n) {Λ : Type}
    (c : RoadCopy Λ) :
    letI := worldMeasurableSpace π.U Λ
    ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ u : ℝ,
      ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π c x) u - (1 / (n : ℝ)) • toPlane c.shift -
        (copyWalk π c x).val.2 u • copyDirection g c)‖ ≤ (g.s : ℝ) / 1000 := by
  let := worldMeasurableSpace π.U Λ
  let := π.U.sampleMeasurable
  have hlaw := prepare_law P F hPF p hp hMoment hAtom μ hμ f g n π c
  have hshift := measurePreserving_shiftInput hPF π.U c.shift
  have hcomp := hshift.comp hlaw
  have htrack : ∀ᵐ q ∂(P.prod (Measure.infinitePi π.U.law)), ∀ u : ℝ,
      ‖g.frame ((1 / (n : ℝ)) • walkPoint ((cond c.isB π.roadB.rule π.roadA.rule) q) u -
        ((cond c.isB π.roadB.rule π.roadA.rule) q).val.2 u • copyDirection g c)‖ ≤ (g.s : ℝ) / 1000
          := by
    cases hb : c.isB
    · simpa [copyDirection, hb] using π.roadA.tracking
    · simpa [copyDirection, hb] using π.roadB.tracking
  filter_upwards [hcomp.quasiMeasurePreserving.ae htrack] with x hx u
  have hu := hx u
  rw [← tracking_translateWalk n (copyDirection g c) _ c.shift u] at hu
  exact hu

end AhlbergHoffman.Strict.Improvement
