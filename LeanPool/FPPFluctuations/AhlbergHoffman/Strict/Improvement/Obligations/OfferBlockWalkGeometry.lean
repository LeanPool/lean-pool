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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferBlockWalkGeometryAuxMain

/-!
# Geometry of the alternative path

Source: Part V, Section 9.3 (the alternative path: the rows `y_j = f_t(j)` rise by `s/4` per column,
the walls and `G` follow their nominal intervals within
`2r + O(1/n)`, "the construction allows ties, repeated wall occurrences and zero weights") and Part
V, Section 9.5 ("For the alternative use (9.5) between
`l, k` and the ordered height ranges on the end walls. Each crossing has drawdown `O(s)` in `ξ₁` and
abscissa in its nominal interval enlarged by `O(s)`. Each
transverse wall lies within `2r + O(1/n)` of its index ... Hence every backward displacement in
their concatenation is at most `C_b s`").
For `L ≥ L₀` there is `C_b ≥ 1` (indexed by `b`, uniform before `s`) such that for a phase `a σ`,
`n` large and divisible, almost surely, for every cut pair `(m, c)`
with `(t, u') = pairEnds L m c` the alternative path `w = offerBlockWalk π L φ m c x` satisfies (a)
`|ξ₂| ≤ C_b s` (the rows descend to `ξ₂ ≈ -(3p/4) s`, `p ≤ b + a₁`,
so `C_b` grows with `b`), (b) backward displacements at most `C_b s`, (c) `|ξ₁(start) - t| ≤ C_b s`
and `|ξ₁(end) - u'| ≤ C_b s`.
Proof: as `primaryBlockWalk_geometry` with the retained strips of the alternative; the end walls
stay in the two retained end windows.
Uses: `crossingMinimizer_spec`, `blockWalk_chain`, `longRoad_offer_agree`, `prepare_tracking`.
Uniform over the initial direction neighborhoods (Part V, Sections 9.2 and 9.5).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The alternative path stays in the band, has backward displacement at most `C_b s` and ends at
the cut levels (Part V, Sections 9.3 and 9.5).
-/
theorem offerBlockWalk_geometry
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∃ C_b : ℝ, 1 ≤ C_b ∧
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < 1 / 10 →
      ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) → NearFaceEndpoints δ₀ g →
        ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ a : ℕ, a < q_s →
          letI := worldMeasurableSpace π.U BlockLabel
          ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ (m : ℤ) (c : Fin 4), ∀ w : AnyWalk,
            offerBlockWalk π L ((a : ℝ) * rowSpacing g) m c x = some w →
            (∀ y ∈ Icc (0 : ℝ) (w.length : ℝ), |abCoord g ((1 / (n : ℝ)) • w.pos y) 1| ≤
              C_b * (g.s : ℝ)) ∧
            (∀ y₁ y₂ : ℝ, 0 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ (w.length : ℝ) →
              abCoord g ((1 / (n : ℝ)) • w.pos y₁) 0 ≤ abCoord g ((1 / (n : ℝ)) • w.pos y₂) 0 + C_b
                * (g.s : ℝ)) ∧
            |abCoord g ((1 / (n : ℝ)) • w.pos 0) 0 - ((pairEnds L m c).1 : ℝ)| ≤ C_b * (g.s : ℝ) ∧
            |abCoord g ((1 / (n : ℝ)) • w.pos (w.length : ℝ)) 0 - ((pairEnds L m c).2 : ℝ)| ≤
              C_b * (g.s : ℝ) := by
  exact OfferBlockWalkGeometryAux.geometry_main P F hPF p hp hMoment hAtom μ hμ f

end AhlbergHoffman.Strict.Improvement
