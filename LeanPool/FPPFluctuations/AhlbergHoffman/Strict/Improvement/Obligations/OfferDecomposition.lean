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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferDecompositionAuxFinal

/-!
# Decomposition of the alternative cost

Source: Part V, Section 9.3. For a deterministic cut pair `(t, u') = pairEnds L m c`, `l = t + 1`,
`k = u' - 1`, the
normalized cost `U(t, u') = offerCost` of the alternative path satisfies
`U(t, u') = ∑_{j = l}^{k - 1} X_j^*/β + e`, `sup_φ E_φ |e| ≤ C_b`, where `X_j^* = link π φ j
(offerRowIndex t j)` is the signed
minimum on the row `y_j` read in the alternative environment `completionWorld π L (offer m c) x`.
`C_b` depends on `b = 24 L`
(chosen after `L`) and is uniform in `s`, in the direction neighborhood and in `n`, `π`, `φ`.
The error is `e = (offerCost - ∑ X_j^*)/β` read with `EReal.toReal` (null events: a missing node,
`⊤` or `⊥` links; they are
null by `primaryNode_spec`, `longRoad_offer_agree`, `completionWorld_law`, `gauge_interpolation`,
`costBounds`, `periodSlope_mean`, `link_lt_top`, `link_negPart_mean`, `link_lt_top`,
`link_negPart_mean` through `completionWorld_law`). The conclusion is a lower integral of
`|e|`, so no integrability clause is needed.
Proof (Part V, Section 9.3): "Add the signed costs in (8.2). At an intermediate wall the remaining
term is the corrected signed
movement from the preceding row center to the next one. The end terms on the walls are the corrected
intervals from `b_l` to
the first center and from the last center to `b_k`. Each interval involves only finitely many
periods in a deterministic window,
with bounds depending only on `b`. (4.8) bounds their absolute means by `C_b β` in total. The two
short `G`-portions
use their own labels. Switch at `c_t, c_{u'}` in the primary environment and at `b_l, b_k` in the
alternative environment, paying
the differences of the gauges at the common vertices. Lemma 4.3 bounds these four differences in
absolute mean
by `Cβ`. The agreement of `G`'s end gauges identifies the intervening labels." In the formal
definition `offerPrice` already is the
telescoped sum of these terms; `e` is the sum of the real terms (`correctedCost` of the walls, the
`G`-portions with gauges).

In `Core/Block.lean`, `offerPrice` rebases the primary `G`-indices `g_t`, `g_{u'}` on the walk of
`G` in the alternative
completion by `longShift` (the occurrence labels of the two walks differ, see
`longRoad_offer_agree`).
Constants: `L₀` before `q_s`; `C_b` after `q_s`.
Uses: `primaryNode_spec`, `longRoad_offer_agree`, `completionWorld_law`, `gauge_interpolation`,
`costBounds`, `periodSlope_mean`, `link_lt_top`, `link_negPart_mean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The alternative cost is the sum of the row links plus an error of mean `O_b(1)` (Part V, Section
9.3). Uniform over the initial direction neighborhoods (Part V, Sections 9.3 and 9.4).
-/
theorem offerDecomposition
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < 1 / 10 →
      ∃ C_b : ℝ, 0 ≤ C_b ∧ ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) →
      NearFaceEndpoints δ₀ g →
      ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ a : ℕ, a < q_s →
        ∀ (m : ℤ) (c : Fin 4),
          letI := worldMeasurableSpace π.U BlockLabel
          ∫⁻ x, ENNReal.ofReal
              |offerCost π L ((a : ℝ) * rowSpacing g) m c x -
                (∑ j ∈ Finset.Ico ((pairEnds L m c).1 + 1) ((pairEnds L m c).2 - 1),
                  (link π ((a : ℝ) * rowSpacing g) j (offerRowIndex (pairEnds L m c).1 j)
                    (completionWorld π L (.offer m c) x)).toReal) / π.value|
            ∂(worldLaw P π.U BlockLabel) ≤ ENNReal.ofReal C_b := by
  exact OfferDecompositionAux.offerDecomposition_main P F hPF p hp hMoment hAtom μ hμ f

end AhlbergHoffman.Strict.Improvement
