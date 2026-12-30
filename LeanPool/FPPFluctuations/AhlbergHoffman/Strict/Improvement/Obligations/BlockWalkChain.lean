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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkChainAuxMain

/-!
# The selected block walks exist, join, and travel physical bonds

Source: Part V, Section 9.1 ("Every traveled bond is physical"), Part V, Section 9.3 ("These are
physical forward journeys"), Part V, Section 9.4 ("Use a
path attaining this minimum, taking the primary at a tie"), Part V, Section 9.5 ("Adjacent
parametrizations join at a shared vertex
occurrence"). For `L ≥ L₀`, `n` large and divisible, at a phase `a σ` of the cycle, almost surely in
the master world and for every
block `m`:
(1) `blockWalk π L φ m x = some w` exists (all nodes exist, all minimizing crossings exist, all wall
and `G` portions are in order,
the chain is nonempty), with at least one edge;
(2) it starts at the vertex of `c_{t_m}` on `G` and finishes at the vertex of `c_{t_{m+1}}` on `G`
(primary completion), so consecutive
block walks join;
(3) every bond traveled by the primary chain is physical in the primary completion (its weight in
`completionWorld π L .primary x` is
the physical weight `x.1`), and every bond traveled by the alternative path of the cut pair `(m, c)`
is physical in the completion
`offer m c` ("Every traveled bond is physical": the crossings and walls lie in the retained band,
the portions of `G` in the retained end
windows, and the rows in the retained strip `|y - f_t(ξ₁)| ≤ s`, Part V, Sections 9.1 and 9.3).
Proof: `primaryNode_spec`, `crossingMinimizer_spec`, the ordering of the occurrences by the nominal
gaps
(Part V, Sections 9.1 and 9.3: the least nominal gap `7s/16` exceeds the link half-width plus the
tracking errors, `s/4` for the alternative), the
tracking of the walls and `G` (`prepare_tracking`), `longRoad_offer_agree` for the rebased
`G`-occurrences of the alternative
(`gt + ⌊longShift⌋` is the occurrence of the vertex of `c_t`).
Uniform over the initial direction neighborhoods (Part V, Sections 9.2 and 9.5). Uses
`prepare_tracking`, `completionWorld_law`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The block walks exist, join at the primary vertices of the selected intersections and travel
physical bonds (Part V, Sections 9.1, 9.3 and 9.4).
-/
theorem blockWalk_chain
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < 1 / 10 →
      ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) → NearFaceEndpoints δ₀ g →
        ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ a : ℕ, a < q_s →
          letI := worldMeasurableSpace π.U BlockLabel
          ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
            (∀ m : ℤ, ∃ w : AnyWalk, blockWalk π L ((a : ℝ) * rowSpacing g) m x = some w ∧ 1 ≤
              w.length ∧
              (∀ gm wm : ℤ, primaryNode π L ((a : ℝ) * rowSpacing g) (selectedEnd π L ((a : ℝ) *
                rowSpacing g) m x) x =
                  some (gm, wm) →
                w.start = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 gm) ∧
              (∀ gm wm : ℤ, primaryNode π L ((a : ℝ) * rowSpacing g) (selectedEnd π L ((a : ℝ) *
                rowSpacing g) (m + 1) x) x =
                  some (gm, wm) →
                w.finish = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 gm)) ∧
            (∀ (m : ℤ) (w : AnyWalk), primaryBlockWalk π L ((a : ℝ) * rowSpacing g) m x = some w →
              ∀ d ∈ w.2.2.darts, (completionWorld π L .primary x).1 ⟨d.edge, d.edge_mem⟩ =
                x.1 ⟨d.edge, d.edge_mem⟩) ∧
            (∀ (m : ℤ) (c : Fin 4) (w : AnyWalk), offerBlockWalk π L ((a : ℝ) * rowSpacing g) m c x
              = some w →
              ∀ d ∈ w.2.2.darts,
                (completionWorld π L (.offer m c) x).1 ⟨d.edge, d.edge_mem⟩ = x.1 ⟨d.edge,
                  d.edge_mem⟩) := by
  exact BlockWalkChainAux.blockWalk_chain_main P F hPF p hp hMoment hAtom μ hμ f

end AhlbergHoffman.Strict.Improvement
