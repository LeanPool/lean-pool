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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ColumnWalkExcessAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingMinimizerSpec
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CompletionWorldLaw

/-!
# The corrected cost of a primary column walk is its price

Source: Part V, Section 9.1 ("For a path `π : x → x'` this cost is `Q_n(π) + ψ(x) - ψ(x')`") and
Part V, Section 9.1 (`Z_j = β⁻¹ min(B_j, L_-, L_+)`).
At a phase `a σ`, for `n` large and divisible, almost surely: if the chosen walk `columnWalk π L φ j
x = some w` of the column `j` exists and
the nodes `c_j = (g_j, w_j)`, `c_{j+1} = (g_{j+1}, w_{j+1})` exist, then the unnormalized price
`crossingPrice` of the column (the
minimum `min(B_j, L_-, L_+)`) equals `Q_n(w) + ψ_{W_j}(c_j) - ψ_{W_{j+1}}(c_{j+1})`, with `Q_n` the
`walkExcess` of `w` in the primary
completion and `ψ` the interpolated gauges (`gaugeAt`) of the two walls at the occurrences of the
nodes.
Proof: the chosen walk is the portion of `G` (then `longPrice` is `forwardExcess` plus the two gauge
terms, and
`forwardExcess` at integer occurrence coordinates is `walkExcess` of `occSegment`) or the row path
`W_j : c_j → a`, the minimizing
crossing, `W_{j+1} : a' → c_{j+1}`; `walkExcess` is additive along concatenation (cost adds, the
tilted displacement adds); the
telescoping of `rowPrice` (`Core/Block.lean` module docstring: `linkCost = Q_j(center_j → a) + Q(γ)
+ Q_{j+1}(a' → center_{j+1}) + ψ_j(center_j) -
ψ_{j+1}(center_{j+1})` and `C_j(c_j, center_j)` additivity of `signedExcess`) with `link = linkCost`
of the minimizing crossing
(`crossingMinimizer_spec`, in the completion world, `completionWorld_law`); the selection rule of
`columnWalk` is the minimum rule of
`crossingPrice` ("using `G` first, then the lower row at a tie"). No `toReal` is involved: both
sides are finite.
Uses `primaryNode_spec`, `forwardExcess` additivity (Core). Pathwise given the minimizer; `∀ g`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The price of a primary column is the corrected cost of its chosen walk (Part V, Section 9.1). -/
theorem columnWalk_excess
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
      ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ (j : ℤ) (w : AnyWalk) (gj wj gj' wj' : ℤ),
        columnWalk π L ((a : ℝ) * rowSpacing g) j x = some w →
        primaryNode π L ((a : ℝ) * rowSpacing g) j x = some (gj, wj) →
        primaryNode π L ((a : ℝ) * rowSpacing g) (j + 1) x = some (gj', wj') →
        crossingPrice π L ((a : ℝ) * rowSpacing g) j x =
          ((AnyWalk.excess f.h n (completionWorld π L .primary x).1 w +
            gaugeAt π (wall g n ((a : ℝ) * rowSpacing g) j) (completionWorld π L .primary x) (wj :
              ℝ) -
            gaugeAt π (wall g n ((a : ℝ) * rowSpacing g) (j + 1)) (completionWorld π L .primary x)
              (wj' : ℝ) : ℝ) :
            EReal) := by
  -- The cost identity is pathwise and requires no arithmetic restriction on the phase.
  obtain ⟨_, _⟩ := And.intro hq hg
  obtain ⟨N, hN⟩ := crossingMinimizer_spec P F hPF p hp hMoment hAtom μ hμ f g
  refine ⟨N, 1, ?_⟩
  intro n hn _ π L a _
  let := worldMeasurableSpace π.U BlockLabel
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hmp := completionWorld_law P F hPF p hp hMoment hAtom μ hμ f g n π L .primary
  have hmin : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ (j : ℤ) (upper : Bool),
      ∃ t : CrossingTriple π ((a : ℝ) * rowSpacing g) j (completionWorld π L .primary x),
        crossingMinimizer π ((a : ℝ) * rowSpacing g) j (primaryRow j upper)
          (completionWorld π L .primary x) = some t ∧
        link π ((a : ℝ) * rowSpacing g) j (primaryRow j upper)
          (completionWorld π L .primary x) =
          (linkCost π ((a : ℝ) * rowSpacing g) j (primaryRow j upper)
            (completionWorld π L .primary x) t.1 t.2.1 t.2.2 : EReal) := by
    apply ae_all_iff.mpr
    intro j
    apply ae_all_iff.mpr
    intro upper
    exact hmp.quasiMeasurePreserving.ae (hN n hn π _ j (primaryRow j upper))
  filter_upwards [hmin] with x hx
  intro j w gj wj gj' wj' hw hj hj'
  unfold columnWalk at hw
  unfold crossingPrice
  split_ifs at hw with hlong hlower
  · rw [min_eq_left hlong]
    exact ColumnWalkExcessAux.long_excess π L _ j x gj wj gj' wj' w hj hj' hw
  · rw [min_eq_right (le_of_not_ge hlong), min_eq_left hlower]
    exact ColumnWalkExcessAux.row_excess π L _ j false x gj wj gj' wj' w hj hj' (hx j false) hw
  · rw [min_eq_right (le_of_not_ge hlong), min_eq_right (le_of_not_ge hlower)]
    exact ColumnWalkExcessAux.row_excess π L _ j true x gj wj gj' wj' w hj hj' (hx j true) hw

end AhlbergHoffman.Strict.Improvement
