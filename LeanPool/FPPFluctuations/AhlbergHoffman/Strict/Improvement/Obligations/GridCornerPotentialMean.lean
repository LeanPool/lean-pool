/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GridCornerPotentialMeanAux

/-!
# Corner potentials are translates in law (`access:collection`)

Source: Part V, Section 7.1 ("its endpoint occurrences are translates in law jointly with the
stationary height … Apply `finite:walk`"),
Part V, Section 7 ("Integer translations in these coordinates preserve the joint law and the row
mesh, since `s = 8000σ` and
`1 = q_s σ`") and `calibration:construction` (Part V, Lemma 3.1 and Section 3.1: finite mean of the
stationary potential, `P(t + x) = P(x) ∘ θ_t`).
The canonical vertex `gridCrossingVertex π i j x` of the grid crossing `(i, j)` (`A`-road label) has
an integrable potential, and the mean
of the potential at the crossing does not depend on `(i, j)`: translating the world by `n (Δ₁ A + Δ₂
B)` (a lattice vector for `q ∣ n`) and
relabelling the grid roads preserves the world law, carries the crossing `(i, j)` to `(i + Δ₁, j +
Δ₂)` (unit-period covariance of each
road along its own direction, `AdmissibleRoad.covariance`) and the potential `potential h n ω x` of
the vertex shifts by the same vector
(`potential_integrable`). Integrability: the corner is within a deterministic finite box almost
surely (tracking, `prepare_tracking`), so
the potential is bounded by the finitely many integrable vertex values. `Pof` is the real potential
of the corner (`0` if absent).
Used by `gridJourney_condMean` and `chainBoxExcess_lower`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The mean potential at a grid crossing is finite and independent of the crossing (Part V, Section
7.1).
-/
theorem gridCorner_potential_mean
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) :
    ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n,
      letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
      (∀ i j : ℤ, Integrable
        (fun x => ((gridCrossingVertex π i j x).map fun v => (potential f.h n x.1 v).toReal).getD 0)
        (worldLaw P π.U (Bool × ℤ))) ∧
      ∀ i j i' j' : ℤ,
        ∫ x, ((gridCrossingVertex π i' j' x).map fun v => (potential f.h n x.1 v).toReal).getD 0
            ∂(worldLaw P π.U (Bool × ℤ)) =
          ∫ x, ((gridCrossingVertex π i j x).map fun v => (potential f.h n x.1 v).toReal).getD 0
            ∂(worldLaw P π.U (Bool × ℤ)) := by
  exact GridCornerPotentialMeanAux.gridCorner_potential_mean_aux P F hPF p hp hMoment hAtom μ hμ f g

end AhlbergHoffman.Strict.Improvement
