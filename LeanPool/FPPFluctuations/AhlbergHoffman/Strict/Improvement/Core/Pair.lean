/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Excess
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.AdmissibleRoad
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.FlatFace

/-!
# Admissible pairs and their value `β`

Source: `def:fb-road` (Part V, Definition 3.2), with tracking radius `r = s/1000` (Part V, Section
3.2) in the oblique norm of the
geometry, and the normalization `β = 1 + β_act` (Part V, Section 3.2), where `β_act` is the larger
of the two actual mean
period excesses `E Q_n(γ_A[0,1])`, `E Q_n(γ_B[0,1])`, measured with `λ_n h` for the supporting form
`h = f.h`.
The two roads of a pair use one private product field (separate arrays inside it are allowed, Part
V, Section 3.2).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}

/-- An admissible pair at scale `n` for the road geometry `g`: an admissible `A`-road and an
admissible `B`-road
on one private field (`def:fb-road`, Part V, Definition 3.2). -/
structure RoadPair (P : Measure Config) [IsProbabilityMeasure P] (g : RoadGeometry f) (n : ℕ+) where
  /-- The private product field. -/
  U : PrivateField
  /-- The road in direction `A`. -/
  roadA : AdmissibleRoad P n g.frame (directionA g) ((g.s : ℝ) / 1000) U
  /-- The road in direction `B`. -/
  roadB : AdmissibleRoad P n g.frame (directionB g) ((g.s : ℝ) / 1000) U

/-- The actual mean period excess `E Q_n(γ[0,1])` of an admissible road, under the joint product law
(Part V, Section 3.2).
-/
noncomputable def periodMean (h : Plane →L[ℝ] ℝ) {n : ℕ+} {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d :
Plane}
    {r : ℝ} {U : PrivateField} (R : AdmissibleRoad P n frame d r U) : ℝ :=
  letI := U.sampleMeasurable
  ∫ q, periodExcess h n q.1 (R.rule q) 0 ∂(P.prod (Measure.infinitePi U.law))

/-- The value `β = 1 + β_act` of a pair (Part V, Section 3.2). -/
noncomputable def RoadPair.value {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) : ℝ :=
  1 + max (periodMean f.h π.roadA) (periodMean f.h π.roadB)

end AhlbergHoffman.Strict.Improvement
