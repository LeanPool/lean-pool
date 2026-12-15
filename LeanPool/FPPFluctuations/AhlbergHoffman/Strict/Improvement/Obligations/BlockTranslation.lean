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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockTranslationAux

/-!
# Translation covariance of the block construction

Source: Part V, Section 9.1 ("For each phase these costs and paths are stationary under translation
by `A`"), Part V, Section 9.4 ("Use spatially
indexed copies of each deterministic-pair construction, translating the block, cuts and rows
together. `f_{t+b}(x + b) = f_t(x) + b s`"),
Part V, Section 9.4 ("These two bounded prefix sums have the same law by translation through `bA`")
and Part V, Section 9.5 ("At every fixed phase this rule commutes
with translation by `bA` and shift of the block index by one").
For a geometry of the cycle (so that `n A`, `n φ B` are lattice vectors for `n` divisible enough),
fixed scale, pair and phase
`φ = a σ`, and every integer `k`: there is a measure preserving map `T` of the master world (the
lattice translation through
`k n A` acting on the physical weights, the private arrays and the private weight copies, together
with the relabeling
`W_j ↦ W_{j+k}` of the walls and, in (b), `offer m c ↦ offer (m + k) c` of the completions; given
existentially so that no new
definition is needed) with
(a) `Z_{i+k}(x) = Z_i(T x)` for all `i`, almost surely;
(b) for the shift `k b` of whole blocks, `Z_{i + k b}(x) = Z_i(T x)` for all `i` and `U_{m+k, c}(x)
= U_{m, c}(T x)` for all `m, c`,
almost surely (`pairEnds L (m + k) c = pairEnds L m c + k b` and `offerRowIndex (t + k b) (j + k b)
= offerRowIndex t j + 8000 k b`).
Consequently the laws of `Z_i`, of the families `(Z_i)_i` and of `V_m` do not depend on `i` resp.
`m`, and the prefix sums
`∑_{i ∈ [m b, t_m)} w_M(Z_i)` and `∑_{i ∈ [(m+1) b, t_{m+1})} w_M(Z_i)` have the same law.
Proof: covariance of admissible roads (`AdmissibleRoad.covariance`, almost sure, with the occurrence
index shift: the integer labels of
`G` and of the walls shift, the indices enter `Z_i`, `U` only through differences), covariance of
the gauges
(`markedGauge_translate`), invariance of the product law under the shift
(`Bridge.measurePreserving_edgeShift`, `law_shift`),
and `latticeFloor` exactness for `n` divisible enough. Uses `prepare_law`, `completionWorld_law`.
The `U` clause relies on the definition in Core of the walk of the alternative, in which the primary
`G`-indices are rebased by `longShift`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The block construction commutes with translation through whole columns, resp. whole blocks (Part
V, Sections 9.1, 9.4 and 9.5).
-/
theorem blockTranslation
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (q_s : ℕ) (hq : q_s % 8000 = 1)
    (hg : (g.s : ℝ) = 8000 / (q_s : ℝ)) :
    ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ L a : ℕ, a < q_s →
      letI := worldMeasurableSpace π.U BlockLabel
      (∀ k : ℤ, ∃ T : World π.U BlockLabel → World π.U BlockLabel,
        MeasurePreserving T (worldLaw P π.U BlockLabel) (worldLaw P π.U BlockLabel) ∧
        ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ i : ℤ,
          crossingCost π L ((a : ℝ) * rowSpacing g) (i + k) x =
            crossingCost π L ((a : ℝ) * rowSpacing g) i (T x)) ∧
      (∀ k : ℤ, ∃ T : World π.U BlockLabel → World π.U BlockLabel,
        MeasurePreserving T (worldLaw P π.U BlockLabel) (worldLaw P π.U BlockLabel) ∧
        ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
          (∀ i : ℤ, crossingCost π L ((a : ℝ) * rowSpacing g) (i + k * blockLength L) x =
            crossingCost π L ((a : ℝ) * rowSpacing g) i (T x)) ∧
          ∀ (m : ℤ) (c : Fin 4), offerCost π L ((a : ℝ) * rowSpacing g) (m + k) c x =
            offerCost π L ((a : ℝ) * rowSpacing g) m c (T x)) := by
  exact BlockTranslationAux.blockTranslation_main P F hPF p hp hMoment hAtom μ hμ f g q_s hq hg

end AhlbergHoffman.Strict.Improvement
