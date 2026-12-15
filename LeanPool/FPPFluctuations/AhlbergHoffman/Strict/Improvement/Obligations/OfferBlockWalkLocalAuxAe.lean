/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferBlockWalkLocalAuxMain
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostLocalAuxMeasure
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MergeWorldMeasurePreserving

/-!
# Helpers for `offerBlockWalk_local`: the cost and the walk of the alternative are almost surely
local

Source: Part V, Sections 9.3 and 9.5.

`offer_ae`: for almost every `x` and almost every `y`, the cost and the walk of the alternative of
the cut pair `c` of the world
`mergeWorld I x y` are those of `x`, when the regions read by the alternative lie in `I`. Almost
surely the walks of `G`, `W_t`,
`W_{u'}` in the primary completion, those of `G` and the walls `W_j`, `t - 1 ≤ j ≤ u' + 1`, in the
alternative completion, and
those of the walls `W_j`, `t + 1 ≤ j ≤ u' - 1`, in the merge of the alternative completions track
their nominal lines
(each completion has the law of the grid world, `completionWorld_law`, and the merge has the world
law again,
`mergeWorld_measurePreserving`); `offer_det` applies.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal
open AhlbergHoffman.Strict.Improvement.LinkLocalityAux
  AhlbergHoffman.Strict.Improvement.CrossingCostLocalAux

namespace AhlbergHoffman.Strict.Improvement.OfferBlockWalkLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- Almost surely in `x` and in `y`, the cost and the walk of the alternative of the cut pair `c` do
not see the merge along a
region containing the regions read. -/
theorem offer_ae (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (c : Fin 4) (I : Set Plane) (hL : 41 ≤ L) (hφ0 : 0
    ≤ φ)
    (hφ1 : φ < 1) (hn : latticeConstant g ≤ (n : ℝ)) (hKs : 4 * latticeConstant g ≤ (g.s : ℝ) * n)
    (hr : roundErr g n ≤ 1 / 2)
    (hex : ∀ (j : ℤ) (i : Fin 2), ∃ z : ℤ, ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g)) i
    = z)
    (hut : (((pairEnds L m c).2 : ℤ) : ℝ) - ((pairEnds L m c).1 : ℤ) ≤ 36 * (L : ℝ))
    (htu : (pairEnds L m c).1 + 3 ≤ (pairEnds L m c).2)
    (hReg : OfferRegion g n L φ (pairEnds L m c).1 (pairEnds L m c).2 I)
    (htrack : ∀ c' : RoadCopy (Bool × ℤ),
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), Tracks π c' x)
    (hcompP : letI := worldMeasurableSpace π.U BlockLabel
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      MeasurePreserving (completionWorld π L .primary) (worldLaw P π.U BlockLabel) (worldLaw P π.U
      (Bool × ℤ)))
    (hcompO : letI := worldMeasurableSpace π.U BlockLabel
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      MeasurePreserving (completionWorld π L (.offer m c)) (worldLaw P π.U BlockLabel)
        (worldLaw P π.U (Bool × ℤ))) :
    letI := worldMeasurableSpace π.U BlockLabel
    ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U BlockLabel),
      offerCost π L φ m c (mergeWorld I x y) = offerCost π L φ m c x ∧
        offerBlockWalk π L φ m c (mergeWorld I x y) = offerBlockWalk π L φ m c x := by
  let := worldMeasurableSpace π.U BlockLabel
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hprob : IsProbabilityMeasure (worldLaw P π.U (Bool × ℤ)) := by
    let := π.U.sampleMeasurable
    have : ∀ i, IsProbabilityMeasure (π.U.law i) := π.U.probability
    unfold worldLaw
    infer_instance
  have hmpG := mergeWorld_measurePreserving P F hPF π.U (Λ := Bool × ℤ) I
  have trA : ∀ (κ : Completion),
      MeasurePreserving (completionWorld π L κ) (worldLaw P π.U BlockLabel) (worldLaw P π.U (Bool ×
      ℤ)) →
      ∀ c' : RoadCopy (Bool × ℤ), ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
        Tracks π c' (completionWorld π L κ x) :=
    fun κ hκ c' => hκ.quasiMeasurePreserving.ae (htrack c')
  have trM : ∀ (κ : Completion),
      MeasurePreserving (completionWorld π L κ) (worldLaw P π.U BlockLabel) (worldLaw P π.U (Bool ×
      ℤ)) →
      ∀ c' : RoadCopy (Bool × ℤ), ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U
      BlockLabel),
        Tracks π c' (mergeWorld I (completionWorld π L κ x) (completionWorld π L κ y)) := by
    intro κ hκ c'
    have h1 := hmpG.quasiMeasurePreserving.ae (htrack c')
    have h2 := Measure.ae_ae_of_ae_prod h1
    exact ae_ae_comp hκ.quasiMeasurePreserving
      (Φ := fun w v => Tracks π c' (mergeWorld I w v)) h2
  have hP : ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
      Tracks π (longRoad g n) (completionWorld π L .primary x) ∧
      Tracks π (wall g n φ (pairEnds L m c).1) (completionWorld π L .primary x) ∧
      Tracks π (wall g n φ (pairEnds L m c).2) (completionWorld π L .primary x) := by
    filter_upwards [trA .primary hcompP (longRoad g n), trA .primary hcompP (wall g n φ (pairEnds L
    m c).1),
      trA .primary hcompP (wall g n φ (pairEnds L m c).2)] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hO : ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
      Tracks π (longRoad g n) (completionWorld π L (.offer m c) x) ∧
      ∀ j : ℤ, (pairEnds L m c).1 - 1 ≤ j → j ≤ (pairEnds L m c).2 + 1 →
        Tracks π (wall g n φ j) (completionWorld π L (.offer m c) x) := by
    have hw : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ j : ℤ, (pairEnds L m c).1 - 1 ≤ j →
        j ≤ (pairEnds L m c).2 + 1 → Tracks π (wall g n φ j) (completionWorld π L (.offer m c) x) :=
        by
      rw [ae_all_iff]
      intro j
      by_cases hj : (pairEnds L m c).1 - 1 ≤ j ∧ j ≤ (pairEnds L m c).2 + 1
      · filter_upwards [trA (.offer m c) hcompO (wall g n φ j)] with x hx
        exact fun _ _ => hx
      · exact Filter.Eventually.of_forall fun x h1 h2 => absurd ⟨h1, h2⟩ hj
    filter_upwards [trA (.offer m c) hcompO (longRoad g n), hw] with x h1 h2
    exact ⟨h1, h2⟩
  have hM : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U BlockLabel),
      ∀ j : ℤ, (pairEnds L m c).1 + 1 ≤ j → j ≤ (pairEnds L m c).2 - 1 →
        Tracks π (wall g n φ j) (mergeWorld I (completionWorld π L (.offer m c) x)
          (completionWorld π L (.offer m c) y)) := by
    have key : ∀ j : ℤ, ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U BlockLabel),
        ((pairEnds L m c).1 + 1 ≤ j → j ≤ (pairEnds L m c).2 - 1 →
          Tracks π (wall g n φ j) (mergeWorld I (completionWorld π L (.offer m c) x)
            (completionWorld π L (.offer m c) y))) := by
      intro j
      by_cases hj : (pairEnds L m c).1 + 1 ≤ j ∧ j ≤ (pairEnds L m c).2 - 1
      · filter_upwards [trM (.offer m c) hcompO (wall g n φ j)] with x hx
        filter_upwards [hx] with y hy
        exact fun _ _ => hy
      · exact Filter.Eventually.of_forall fun x =>
          Filter.Eventually.of_forall fun y h1 h2 => absurd ⟨h1, h2⟩ hj
    filter_upwards [ae_all_iff.2 key] with x hx
    exact ae_all_iff.2 hx
  filter_upwards [hP, hO, hM] with x hPx hOx hMx
  filter_upwards [hMx] with y hMy
  exact offer_det π L φ m c I x y hL hφ0 hφ1 hn hKs hr hex hut htu hReg
    hPx.1 hPx.2.1 hPx.2.2 hOx.1 hOx.2 hMy

end AhlbergHoffman.Strict.Improvement.OfferBlockWalkLocalAux
