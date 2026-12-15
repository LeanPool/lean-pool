/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Gauge
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PotentialIntegrable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AnchorMeansAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AnchorMeansAux

/-!
# Stationarity of the potential at marked cuts (anchor means)

Source: Part V, Section 4.2. Stationarity of the potential jointly with each translated road: at the
marked cut of
any level `i` of any copy `c` (any lattice translation, any label, in any world) the potential is
integrable and its
mean is the anchor mean `E P(X_d^0)` of the road type `d` of `c`. Consequently `E[P(Y) - P(X)] =
m_{d_Y} - m_{d_X}`
at marked cuts of arbitrary origins and either type. Proof: transfer to the reference one-label
world by
`prepare_law`, shift invariance of the iid weights and of the private product law, the shift
identity of
`potential_integrable`, unit-period covariance of the road for the integer level `i`, and the bound
of the
cut vertex to a finite box by tracking (so integrability follows from `potential_integrable`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The potential at any marked cut of a type-`d` copy is integrable with mean `E P(X_d^0)` (Part V,
Section 4.2).
-/
theorem anchorMeans
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n) {Λ : Type}
    (c : RoadCopy Λ) (i : ℤ) :
    letI := worldMeasurableSpace π.U Λ
    Integrable (fun x => (occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c x i)).toReal)
        (worldLaw P π.U Λ) ∧
      ∫ x, (occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c x i)).toReal
          ∂(worldLaw P π.U Λ) = anchorMean π c.isB := by
  let := worldMeasurableSpace π.U Λ
  have hpi := potential_integrable P F hPF p hp hMoment hAtom μ hμ f n
  refine ⟨AnchorMeansAux.integrable_cutPotential F hPF p hp hMoment hAtom hμ hpi.1 π c i, ?_⟩
  have h1 := AnchorMeansAux.integral_cutPotential_level F hPF p hp hMoment hAtom hμ hpi.2.1 π c i
  have h2 := AnchorMeansAux.integral_cutPotential_shift F hPF hpi.2.1 π c 0
  have h3 := AnchorMeansAux.integral_cutPotential_label π c 0
  exact h1.trans (h2.trans h3)

end AhlbergHoffman.Strict.Improvement
