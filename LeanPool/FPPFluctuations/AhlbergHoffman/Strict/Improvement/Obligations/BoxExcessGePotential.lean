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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BoxExcessGePotentialAux

/-!
# A box passage time exceeds the potential difference (Part V, Proposition 7.1)

Source: Part V, Section 7.1 ("The mean excess of the entire physical walk is nonnegative by (3.3)";
the box minimizers are the
competing walks) with the stationary potential (3.1) of Part V, Section 3.1. Pathwise: `P(y) = sup_z
{λ_n h(z - y) - T(y, z)}`
gives, by the triangle inequality for passage times, `T(p, q) - λ_n h(q - p) ≥ P(q) - P(p)` for
every pair of vertices with finite potential; the
box passage time `restrictedPassage` (infimum over walks in the bonds of the box) is at least `T(p,
q)`. Hence, almost surely (both corners exist
by `crossingVertex_spec`, the potentials are finite by `potential_integrable`, and the restricted
passage time is finite by the walk along the bottom and right roads, Part V, Section 7.1),
`P(q_z) - P(p_z) ≤ boxExcess π S z x`, with `p_z = southWestCorner`, `q_z = northEastCorner` (both
are `gridCrossingVertex`, Core/Access), and `Pof`
the real potential of a corner (`0` if absent).
Used by `chainBoxExcess_lower`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- A box excess is at least the potential difference of its corners (Part V, Section 7.1). -/
theorem boxExcess_ge_potential
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) :
    ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n, ∀ (S : ℕ) (z : ℤ × ℤ),
      letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
        ((northEastCorner π S z x).map fun v => (potential f.h n x.1 v).toReal).getD 0 -
            ((southWestCorner π S z x).map fun v => (potential f.h n x.1 v).toReal).getD 0 ≤
          boxExcess π S z x := by
  exact BoxExcessGePotentialAux.boxExcess_ge_potential_aux P F hPF p hp hMoment hAtom μ hμ f g

end AhlbergHoffman.Strict.Improvement
