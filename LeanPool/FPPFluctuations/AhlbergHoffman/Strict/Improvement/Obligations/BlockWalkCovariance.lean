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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkCovarianceAuxMain

/-!
# Translation covariance of the block walks

Source: Part V, Section 9.5 ("At every fixed phase this rule commutes with translation by `bA` and
shift of the block index by one") and Part V, Section 9.5 ("The pairs `(P_m, ψ_m)` and
`(P_{m+1}, ψ_{m+1})` have the same law by the stated translation, including the interpolation of the
labels"), Part V, Section 9.4 ("translating the block, cuts and rows together").
For `n` large and divisible, at a phase `a σ`, every integer `k` and lattice vector `z` with
`toPlane z = k b (n A)` (`n A` is a lattice vector, `AdmissibleRoad.period_lattice`):
the translation `translateBlockWorld π z (k b) k` of the master world (physical weights, private
copies and arrays read `z` further along, walls `W_i ↦ W_{i + k b}`, completions
`offer m c ↦ offer (m + k) c`, Core) preserves the world law, and almost surely for every block `m`
the selected end of block `m + k` in `x` is that of block `m` in the translated
world plus `k b`, and the block walk of `m + k` in `x` is the translate by `z` of the block walk of
`m` in the translated world (`AnyWalk.translate`).
Proof: covariance of the admissible roads (`AdmissibleRoad.covariance`, almost sure, with the
occurrence index shift: the integer labels of `G` and the walls shift; they enter the walks
only through index differences and through `longShift`, which shifts by the difference of the two
index shifts), covariance of the gauges (`markedGauge_translate`), exactness of
`latticeFloor` for `n` divisible enough, invariance of the product law
(`Bridge.measurePreserving_edgeShift`, `U.law_shift`), the choice rule (first minimizer in the
relative order,
`crossingMinimizer`) is translation covariant by construction.
Uses `prepare_law`, `crossingMinimizer_spec`, `completionWorld_law`. `∀ g` (only `N, q` after `g`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The block walks commute with translation through whole blocks (Part V, Section 9.5). -/
theorem blockWalk_covariance
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (q_s : ℕ) (_hq : q_s % 8000 = 1)
    (_hg : (g.s : ℝ) = 8000 / (q_s : ℝ)) :
    ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ L a : ℕ, a < q_s →
      ∀ (k : ℤ) (z : ℤ × ℤ), toPlane z = ((k * blockLength L : ℤ) : ℝ) • ((n : ℝ) • directionA g) →
        letI := worldMeasurableSpace π.U BlockLabel
        MeasurePreserving (translateBlockWorld π z (k * blockLength L) k) (worldLaw P π.U
          BlockLabel)
          (worldLaw P π.U BlockLabel) ∧
        ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ m : ℤ,
          selectedEnd π L ((a : ℝ) * rowSpacing g) (m + k) x =
              selectedEnd π L ((a : ℝ) * rowSpacing g) m (translateBlockWorld π z (k * blockLength
                L) k x) +
                k * blockLength L ∧
            blockWalk π L ((a : ℝ) * rowSpacing g) (m + k) x =
              (blockWalk π L ((a : ℝ) * rowSpacing g) m (translateBlockWorld π z (k * blockLength
                L) k x)).map
                (AnyWalk.translate z) := by
  refine ⟨1, 1, fun n _ _ π L a _ k z hz => ?_⟩
  refine ⟨BlockWalkCovarianceAux.measurePreserving_translateBlockWorld F hPF π z _ k, ?_⟩
  filter_upwards [BlockWalkCovarianceAux.ae_mgood F hPF p hp hMoment hAtom hμ π L
    ((a : ℝ) * rowSpacing g) hz] with x hx m
  exact ⟨BlockWalkCovarianceAux.selectedEnd_translate hz hx m,
    BlockWalkCovarianceAux.blockWalk_translate hz hx m⟩

end AhlbergHoffman.Strict.Improvement
