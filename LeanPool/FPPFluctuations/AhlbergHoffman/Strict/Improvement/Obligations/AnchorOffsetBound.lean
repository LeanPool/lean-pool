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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AnchorOffsetBoundAuxMain

/-!
# The reference-label offset `m_B` is `O(β + n^ξ)`

Source: Part V, Section 4.3 ("Use `m_A = 0` as common reference. At nominal point zero the signed
trip between `X_A^0, X_B^0` has absolute
mean `O_s(β + n^ξ)` by this raw bound. Lemma `found:lem-network` bounds its `L¹` distance to
`P(X_B^0) - P(X_A^0)` by `Cβ`, so `|m_B| ≤ C_s (β + n^ξ)`"),
`ξ = 9/10`. For every `π`, `|m_d| ≤ C (β + n^{9/10})` (`m_A = 0` by definition of `anchorOffset`).
Proof: `m_B = E W₀`
with `W₀ = P(X_B^0) - P(X_A^0)` in the one-label world; `E|W₀ - T₀| ≤ Cβ` for the signed trip `T₀`
of `networkComparison` (`ρ = 0`, `o = 0`);
`|T₀|` is at most the sum of `|forward excess|` of two sub-intervals of at most two periods each,
which by `portionExcess_ge` and `q = Q(i, i+1)`
has `E|q| ≤ β + 2 E K` with `E K ≤ C n^{9/10}` (`metric_lowerDeficit_mean`; the positions lie in a
box of fixed size by `copyWalk_tracking`).
Uniform over the initial direction neighborhoods (convention U; `s` fixed, the proof's `C_s`).
Used by `windowAux'_mean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The anchor offsets are `O(β + n^{9/10})` (Part V, Section 4.3). Uniform over the initial
direction neighborhoods (Part V, Sections 3.2 and 4.3).
-/
theorem anchorOffset_bound
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ s : ℚ, ∃ C : ℝ, 0 < C ∧
    ∀ g : RoadGeometry f, g.s = s → NearFaceEndpoints δ₀ g →
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ isB : Bool,
      |anchorOffset π isB| ≤ C * (π.value + (n : ℝ) ^ (9 / 10 : ℝ)) := by
  exact AnchorOffsetBoundAux.main P F hPF p hp hMoment hAtom μ hμ f

end AhlbergHoffman.Strict.Improvement
