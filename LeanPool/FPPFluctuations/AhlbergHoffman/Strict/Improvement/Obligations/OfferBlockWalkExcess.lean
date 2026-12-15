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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingMinimizerSpec
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CompletionWorldLaw
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferBlockWalkExcessAux

/-!
# The alternative price as a corrected walk cost

Source: Part V, Section 9.3 (the alternative path). For `L ≥ L₀`, a phase `a σ` of the cycle, almost
surely, for every
cut pair `(m, c)` with `(t, u') = pairEnds L m c`: if `offerBlockWalk π L φ m c x = some w` and the
primary nodes `c_t = (g_t, w_t)`,
`c_{u'} = (g_{u'}, w_{u'})` exist, then
`offerPrice π L φ m c x = Q_n^O(w) + ψ_{W_t}(c_t) - ψ_{W_{u'}}(c_{u'})`, with `Q_n^O` the
`walkExcess` of `w` in the alternative
completion's weights and the two gauges read in the primary completion (the primary endpoint
labels).
Proof: the derivation in the module docstring of `Core/Block.lean` (the eleven terms of `offerPrice`
against the portions of `w`: `G` from
`c_t` to `b_l` (the primary occurrence rebased by `longShift` is the occurrence of `c_t`,
`longRoad_offer_agree`), wall `l` to the
minimizing crossing, the crossings (`link = linkCost` of the minimizers, `crossingMinimizer_spec`,
`primaryNode_spec`, `longRoad_offer_agree`, `completionWorld_law` in the completion world),
the common walls between consecutive crossings, wall `k` to `b_k`, `G` to `c_{u'}`; `walkExcess`
additivity and the telescoping of the
wall gauges at the row centers and at `b_l, b_k`). Both sides are finite.
Uniform over the initial direction neighborhoods (Part V, Sections 9.2 and 9.5). Uses:
`crossingMinimizer_spec`, `primaryNode_spec`, `longRoad_offer_agree`, `completionWorld_law`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The alternative price is the corrected cost of the alternative walk with the primary endpoint
labels (Part V, Section 9.3).
-/
theorem offerBlockWalk_excess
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
          ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ (m : ℤ) (c : Fin 4) (w : AnyWalk) (gt wt gu wu : ℤ),
            offerBlockWalk π L ((a : ℝ) * rowSpacing g) m c x = some w →
            primaryNode π L ((a : ℝ) * rowSpacing g) (pairEnds L m c).1 x = some (gt, wt) →
            primaryNode π L ((a : ℝ) * rowSpacing g) (pairEnds L m c).2 x = some (gu, wu) →
            offerPrice π L ((a : ℝ) * rowSpacing g) m c x =
              ((AnyWalk.excess f.h n (completionWorld π L (.offer m c) x).1 w +
                gaugeAt π (wall g n ((a : ℝ) * rowSpacing g) (pairEnds L m c).1) (completionWorld π
                  L .primary x) (wt : ℝ) -
                gaugeAt π (wall g n ((a : ℝ) * rowSpacing g) (pairEnds L m c).2) (completionWorld π
                  L .primary x) (wu : ℝ) : ℝ) :
                EReal) := by
  refine ⟨1, one_pos, 17, by norm_num, fun L hL q_s _ _ g _ _ => ?_⟩
  obtain ⟨N₀, hN₀⟩ := crossingMinimizer_spec P F hPF p hp hMoment hAtom μ hμ f g
  have hs0 : 0 < (g.s : ℝ) := Rat.cast_pos.mpr g.s_pos
  have hK0 : 0 ≤ latticeConstant g := le_trans (norm_nonneg _) (le_max_left _ _)
  refine ⟨max N₀ ⟨⌈latticeConstant g + 4 * latticeConstant g / (g.s : ℝ)⌉₊ + 1, Nat.succ_pos _⟩, 1,
    fun n hn _ π a _ => ?_⟩
  have hn₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn' : latticeConstant g + 4 * latticeConstant g / (g.s : ℝ) ≤ (n : ℝ) := by
    have h0 : ⌈latticeConstant g + 4 * latticeConstant g / (g.s : ℝ)⌉₊ + 1 ≤ (n : ℕ) :=
      le_trans (le_max_right _ _) hn
    have h1 : ((⌈latticeConstant g + 4 * latticeConstant g / (g.s : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) :=
      by
      exact_mod_cast h0
    have h2 := Nat.le_ceil (latticeConstant g + 4 * latticeConstant g / (g.s : ℝ))
    push_cast at h1
    linarith
  have hdiv : 0 ≤ 4 * latticeConstant g / (g.s : ℝ) := by positivity
  have hK : latticeConstant g ≤ (n : ℝ) := by linarith
  have hKs : 4 * latticeConstant g ≤ (g.s : ℝ) * n := by
    have h3 : 4 * latticeConstant g / (g.s : ℝ) ≤ (n : ℝ) := by linarith
    rw [div_le_iff₀ hs0] at h3
    linarith
  let := worldMeasurableSpace π.U BlockLabel
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hmin : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ (m : ℤ) (c : Fin 4) (j : ℤ),
      ∃ tj : CrossingTriple π ((a : ℝ) * rowSpacing g) j (completionWorld π L (.offer m c) x),
        crossingMinimizer π ((a : ℝ) * rowSpacing g) j (offerRowIndex (pairEnds L m c).1 j)
          (completionWorld π L (.offer m c) x) = some tj ∧
        link π ((a : ℝ) * rowSpacing g) j (offerRowIndex (pairEnds L m c).1 j)
          (completionWorld π L (.offer m c) x) =
          (linkCost π ((a : ℝ) * rowSpacing g) j (offerRowIndex (pairEnds L m c).1 j)
            (completionWorld π L (.offer m c) x) tj.1 tj.2.1 tj.2.2 : EReal) := by
    refine ae_all_iff.mpr fun m => ae_all_iff.mpr fun c => ae_all_iff.mpr fun j => ?_
    exact (completionWorld_law P F hPF p hp hMoment hAtom μ hμ f g n π L (.offer m
      c)).quasiMeasurePreserving.ae
      (hN₀ n hn₀ π _ j (offerRowIndex (pairEnds L m c).1 j))
  filter_upwards [hmin] with x hx
  intro m c w gt wt gu wu hw hpt hpu
  have hL17 : 17 ≤ L := hL
  have hs₁ := OfferBlockWalkExcessAux.longShift_int π L hL17 hK m c x (Or.inl rfl) hKs
  have hs₂ := OfferBlockWalkExcessAux.longShift_int π L hL17 hK m c x (Or.inr rfl) hKs
  exact OfferBlockWalkExcessAux.offerPrice_eq_excess π L (by omega) _ m c x hs₁ hs₂ (hx m c) w gt
    wt gu wu
    hw hpt hpu

end AhlbergHoffman.Strict.Improvement
