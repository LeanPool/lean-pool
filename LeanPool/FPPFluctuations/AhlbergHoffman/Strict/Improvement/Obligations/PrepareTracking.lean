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

/-!
# Tracking of a prepared copy

Source: Part V, Section 3.2 ("Every traversed edge has its physical weight") with the tracking
clause of Definition 3.2
(Part V, Definition 3.2) and the strip `r + K_lat/n` of Part V, Section 3.2. Almost surely under the
world law, every edge occurrence of the walk of a
prepared road copy lies in the strip `stripEdges g n (copyDirection g c) c.shift`, so the cost it
pays is the physical
one. Edge occurrence `i` is the step from vertex `i` to vertex `i + 1` of `copyWalk π c x`.
Proof: by `prepare_law` the input `(mix ∘ edgeShift, array ∘ shift)` of the translated rule has the
law
`P.prod (infinitePi U.law)` (`Bridge.measurePreserving_edgeShift`, `PrivateField.law_shift`), where
the tracking clause of
`AdmissibleRoad` holds almost surely for all occurrence coordinates; the midpoint of occurrence `i`
is the walk point at
`i + 1/2` and the translation by `c.shift` moves the nominal line `{t d}` to `{c.shift/n + t d}`, so
the midpoint is within
`r ≤ r + K_lat/n` of the line (`K_lat ≥ 0`).
Uses: `prepare_law`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Every edge occurrence of a prepared copy lies in its strip, almost surely (Part V, Section 3.2).
-/
theorem prepare_tracking
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n) {Λ : Type}
    (c : RoadCopy Λ) :
    letI := worldMeasurableSpace π.U Λ
    ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ i : ℤ,
      (⟨s((copyWalk π c x).val.1 i, (copyWalk π c x).val.1 (i + 1)),
          (copyWalk π c x).property.1 i⟩ : Edge) ∈
        stripEdges g n (copyDirection g c) c.shift := by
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
  filter_upwards [hcomp.quasiMeasurePreserving.ae htrack] with x hx i
  have hi := hx ((i : ℝ) + 1 / 2)
  rw [walkPoint_intCast_add_half] at hi
  exact mem_stripEdges_of_tracking g n (copyDirection g c) c.shift _ _ _ rfl _ hi

end AhlbergHoffman.Strict.Improvement
