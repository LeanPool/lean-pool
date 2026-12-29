/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CompletionWorldLawAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostAbsMeanAuxMeasure
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkMeasurableAux

/-!
# Helpers for `offerIndependence`: measurability of the costs `Z_i` and `U`

Source: Part V, Section 9.3 and (9.8) ("Measurability of `U` and `Z_i` is included").

The column cost `Z_i` is the cost of the primary completion in the grid world
(`crossingCost_eq_gCost`), which is
measurable (`CrossingCostAbsMeanAux.measurable_gCost`), composed with the measurable map
`completionWorld`.
The alternative price `U` reads two completions of the master world, the primary one `wP` (the four
end terms at the
primary nodes) and the alternative one `wO`. Once the four nodes `c_t, c_{u'}, b_l, b_k` are fixed
(each node has
measurable fibres, selecting by their countably many values keeps measurability) the price is a sum
of measurable
functions of `wP` and `wO`: gauges and corrected costs at fixed occurrences, the links, the forward
excesses of `G`
with the measurable offsets `longShift`.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.OfferIndependenceAux

open CrossingCostLocalAux CrossingCostAbsMeanAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- Every completion of the master world is measurable. -/
theorem measurable_completionWorld {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P
  F)
    (π : RoadPair P g n) (L : ℕ) (κ : Completion) :
    letI := worldMeasurableSpace π.U BlockLabel
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (completionWorld π L κ) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  exact (CompletionWorldLawAux.completion_law hPF π L κ).measurable

/-- The cost `Z_i` of the column `i` is measurable. -/
theorem measurable_crossingCost {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (i : ℤ) :
    letI := worldMeasurableSpace π.U BlockLabel
    Measurable (crossingCost π L φ i) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  exact (measurable_gCost π φ i).comp (measurable_completionWorld hPF π L .primary)

/-- The offset `longShift` is measurable. -/
theorem measurable_longShift {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (π : RoadPair P g n) (L : ℕ) (κ : Completion) (e : ℤ) :
    letI := worldMeasurableSpace π.U BlockLabel
    Measurable (longShift π L κ e) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  have h := fun κ' : Completion =>
    (Roads.measurable_cutParameter (copyMeasurable_walk π (longRoad g n)) ((e : ℝ) - 1)).comp
      (measurable_completionWorld hPF π L κ')
  exact (h κ).sub (h .primary)

/-- The part of the alternative price after the four nodes are fixed. -/
noncomputable def offerBody (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (p : Fin 4)
    (gt wt gu wu gl wl gk wk : ℤ) (x : World π.U BlockLabel) : EReal :=
  (( gaugeAt π (wall g n φ (pairEnds L m p).1) (completionWorld π L .primary x) wt +
          forwardExcess f.h n (completionWorld π L (.offer m p) x).1
            (copyWalk π (longRoad g n) (completionWorld π L (.offer m p) x))
            ((gt : ℝ) + longShift π L (.offer m p) (pairEnds L m p).1 x) gl -
          gaugeAt π (wall g n φ ((pairEnds L m p).1 + 1)) (completionWorld π L (.offer m p) x) wl +
          correctedCost π (wall g n φ ((pairEnds L m p).1 + 1)) (completionWorld π L (.offer m p)
            x) (wl : ℝ)
            (wallCenter π φ ((pairEnds L m p).1 + 1) (offerRowIndex (pairEnds L m p).1 ((pairEnds L
              m p).1 + 1))
              (completionWorld π L (.offer m p) x)) : ℝ) : EReal) +
        (∑ j ∈ Finset.Ico ((pairEnds L m p).1 + 1) ((pairEnds L m p).2 - 1),
          link π φ j (offerRowIndex (pairEnds L m p).1 j) (completionWorld π L (.offer m p) x)) +
        (( (∑ j ∈ Finset.Ico ((pairEnds L m p).1 + 1 + 1) ((pairEnds L m p).2 - 1),
            correctedCost π (wall g n φ j) (completionWorld π L (.offer m p) x)
              (wallCenter π φ j (offerRowIndex (pairEnds L m p).1 (j - 1)) (completionWorld π L
                (.offer m p) x))
              (wallCenter π φ j (offerRowIndex (pairEnds L m p).1 j) (completionWorld π L (.offer m
                p) x))) +
          correctedCost π (wall g n φ ((pairEnds L m p).2 - 1)) (completionWorld π L (.offer m p) x)
            (wallCenter π φ ((pairEnds L m p).2 - 1)
              (offerRowIndex (pairEnds L m p).1 ((pairEnds L m p).2 - 1 - 1))
              (completionWorld π L (.offer m p) x)) (wk : ℝ) +
          gaugeAt π (wall g n φ ((pairEnds L m p).2 - 1)) (completionWorld π L (.offer m p) x) wk +
          forwardExcess f.h n (completionWorld π L (.offer m p) x).1
            (copyWalk π (longRoad g n) (completionWorld π L (.offer m p) x)) gk
            ((gu : ℝ) + longShift π L (.offer m p) (pairEnds L m p).2 x) -
          gaugeAt π (wall g n φ (pairEnds L m p).2) (completionWorld π L .primary x) wu : ℝ) :
            EReal)

/-- The alternative price as a selection of `offerBody` by the four nodes. -/
noncomputable def offerSel (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (p : Fin 4)
    (a b c d : Option (ℤ × ℤ)) (x : World π.U BlockLabel) : EReal :=
  match a, b, c, d with
  | some (gt, wt), some (gu, wu), some (gl, wl), some (gk, wk) =>
      offerBody π L φ m p gt wt gu wu gl wl gk wk x
  | _, _, _, _ => ⊤

theorem offerPrice_eq_sel (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (p : Fin 4)
    (x : World π.U BlockLabel) :
    offerPrice π L φ m p x =
      offerSel π L φ m p (primaryNode π L φ (pairEnds L m p).1 x) (primaryNode π L φ (pairEnds L m
        p).2 x)
        (offerNode π L φ m p ((pairEnds L m p).1 + 1) x) (offerNode π L φ m p ((pairEnds L m p).2 -
          1) x) x := by
  unfold offerPrice offerSel offerBody
  generalize primaryNode π L φ (pairEnds L m p).1 x = a
  generalize primaryNode π L φ (pairEnds L m p).2 x = b
  generalize offerNode π L φ m p ((pairEnds L m p).1 + 1) x = c
  generalize offerNode π L φ m p ((pairEnds L m p).2 - 1) x = d
  rcases a with _ | ⟨gt, wt⟩ <;> rcases b with _ | ⟨gu, wu⟩ <;> rcases c with _ | ⟨gl, wl⟩ <;>
    rcases d with _ | ⟨gk, wk⟩ <;> rfl

/-- With the four nodes fixed, the price is a measurable function of the master world. -/
theorem measurable_offerBody {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (p : Fin 4) (gt wt gu wu gl wl gk wk : ℤ) :
    letI := worldMeasurableSpace π.U BlockLabel
    Measurable (offerBody π L φ m p gt wt gu wu gl wl gk wk) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  have hP := measurable_completionWorld hPF π L .primary
  have hO := measurable_completionWorld hPF π L (.offer m p)
  have hWalk : Measurable (fun x : World π.U BlockLabel =>
      (copyWalk π (longRoad g n) (completionWorld π L (.offer m p) x)).val) :=
    (copyMeasurable_walk π (longRoad g n)).comp hO
  have hW1 : Measurable (fun x : World π.U BlockLabel => (completionWorld π L (.offer m p) x).1) :=
    measurable_fst.comp hO
  have hc (j k : ℤ) : Measurable (wallCenter π φ j k) :=
    Roads.measurable_cutParameter (copyMeasurable_walk π (gridRoad g n φ (true, j))) _
  have hcO (j k : ℤ) : Measurable (fun x : World π.U BlockLabel =>
      wallCenter π φ j k (completionWorld π L (.offer m p) x)) := (hc j k).comp hO
  have hgP (j : ℤ) (a : ℤ) : Measurable (fun x : World π.U BlockLabel =>
      gaugeAt π (wall g n φ j) (completionWorld π L .primary x) (a : ℝ)) :=
    (LinkMeasurableAux.gauge π (wall g n φ j) (u := fun _ => (a : ℝ)) measurable_const).comp hP
  have hgO (j : ℤ) (a : ℤ) : Measurable (fun x : World π.U BlockLabel =>
      gaugeAt π (wall g n φ j) (completionWorld π L (.offer m p) x) (a : ℝ)) :=
    (LinkMeasurableAux.gauge π (wall g n φ j) (u := fun _ => (a : ℝ)) measurable_const).comp hO
  have hls (e : ℤ) : Measurable (fun x : World π.U BlockLabel => longShift π L (.offer m p) e x) :=
    measurable_longShift hPF π L (.offer m p) e
  have hfwd (a b : World π.U BlockLabel → ℝ) (ha : Measurable a) (hb : Measurable b) :
      Measurable (fun x : World π.U BlockLabel =>
        forwardExcess f.h n (completionWorld π L (.offer m p) x).1
          (copyWalk π (longRoad g n) (completionWorld π L (.offer m p) x)) (a x) (b x)) :=
    copyMeasurable_forward f.h n hW1 hWalk ha hb
  have hcorr (j : ℤ) (a b : World π.U (Bool × ℤ) → ℝ) (ha : Measurable a) (hb : Measurable b) :
      Measurable (fun x : World π.U BlockLabel =>
        correctedCost π (wall g n φ j) (completionWorld π L (.offer m p) x)
          (a (completionWorld π L (.offer m p) x)) (b (completionWorld π L (.offer m p) x))) :=
    (LinkMeasurableAux.corrected π (wall g n φ j) ha hb).comp hO
  have hfw1 : Measurable (fun x : World π.U BlockLabel =>
      forwardExcess f.h n (completionWorld π L (.offer m p) x).1
        (copyWalk π (longRoad g n) (completionWorld π L (.offer m p) x))
        ((gt : ℝ) + longShift π L (.offer m p) (pairEnds L m p).1 x) (gl : ℝ)) :=
    hfwd _ _ (measurable_const.add (hls _)) measurable_const
  have hfw2 : Measurable (fun x : World π.U BlockLabel =>
      forwardExcess f.h n (completionWorld π L (.offer m p) x).1
        (copyWalk π (longRoad g n) (completionWorld π L (.offer m p) x)) (gk : ℝ)
        ((gu : ℝ) + longShift π L (.offer m p) (pairEnds L m p).2 x)) :=
    hfwd _ _ measurable_const (measurable_const.add (hls _))
  have hcr1 : Measurable (fun x : World π.U BlockLabel =>
      correctedCost π (wall g n φ ((pairEnds L m p).1 + 1)) (completionWorld π L (.offer m p) x)
        (wl : ℝ)
        (wallCenter π φ ((pairEnds L m p).1 + 1) (offerRowIndex (pairEnds L m p).1 ((pairEnds L m
          p).1 + 1))
          (completionWorld π L (.offer m p) x))) :=
    hcorr _ (fun _ => (wl : ℝ)) (fun w => wallCenter π φ _ _ w) measurable_const (hc _ _)
  have hcr2 : Measurable (fun x : World π.U BlockLabel =>
      correctedCost π (wall g n φ ((pairEnds L m p).2 - 1)) (completionWorld π L (.offer m p) x)
        (wallCenter π φ ((pairEnds L m p).2 - 1)
          (offerRowIndex (pairEnds L m p).1 ((pairEnds L m p).2 - 1 - 1))
          (completionWorld π L (.offer m p) x)) (wk : ℝ)) :=
    hcorr _ (fun w => wallCenter π φ _ _ w) (fun _ => (wk : ℝ)) (hc _ _) measurable_const
  have hs1 : Measurable (fun x : World π.U BlockLabel =>
      ∑ j ∈ Finset.Ico ((pairEnds L m p).1 + 1) ((pairEnds L m p).2 - 1),
        link π φ j (offerRowIndex (pairEnds L m p).1 j) (completionWorld π L (.offer m p) x)) := by
    refine Finset.measurable_sum _ fun j _ => ?_
    exact (LinkMeasurableAux.measurable_link π φ j _).comp hO
  have hs2 : Measurable (fun x : World π.U BlockLabel =>
      ∑ j ∈ Finset.Ico ((pairEnds L m p).1 + 1 + 1) ((pairEnds L m p).2 - 1),
        correctedCost π (wall g n φ j) (completionWorld π L (.offer m p) x)
          (wallCenter π φ j (offerRowIndex (pairEnds L m p).1 (j - 1)) (completionWorld π L (.offer
            m p) x))
          (wallCenter π φ j (offerRowIndex (pairEnds L m p).1 j) (completionWorld π L (.offer m p)
            x))) := by
    refine Finset.measurable_sum _ fun j _ => ?_
    exact hcorr _ (fun w => wallCenter π φ j _ w) (fun w => wallCenter π φ j _ w) (hc _ _) (hc _ _)
  have hgP1 := hgP (pairEnds L m p).1 wt
  have hgP2 := hgP (pairEnds L m p).2 wu
  have hgO1 := hgO ((pairEnds L m p).1 + 1) wl
  have hgO2 := hgO ((pairEnds L m p).2 - 1) wk
  unfold offerBody
  exact ((((hgP1.add hfw1).sub hgO1).add hcr1).coe_real_ereal.add hs1).add
    (((((hs2.add hcr2).add hgO2).add hfw2).sub hgP2).coe_real_ereal)

/-- The price of the alternative path is measurable. -/
theorem measurable_offerPrice {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (p : Fin 4) :
    letI := worldMeasurableSpace π.U BlockLabel
    Measurable (offerPrice π L φ m p) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  have hP := measurable_completionWorld hPF π L .primary
  have hO := measurable_completionWorld hPF π L (.offer m p)
  have hk1 : ∀ v, MeasurableSet {x : World π.U BlockLabel |
      primaryNode π L φ (pairEnds L m p).1 x = v} :=
    fun v => (measurableSet_gNode_eq π φ (pairEnds L m p).1 v).preimage hP
  have hk2 : ∀ v, MeasurableSet {x : World π.U BlockLabel |
      primaryNode π L φ (pairEnds L m p).2 x = v} :=
    fun v => (measurableSet_gNode_eq π φ (pairEnds L m p).2 v).preimage hP
  have hk3 : ∀ v, MeasurableSet {x : World π.U BlockLabel |
      offerNode π L φ m p ((pairEnds L m p).1 + 1) x = v} :=
    fun v => (measurableSet_gNode_eq π φ ((pairEnds L m p).1 + 1) v).preimage hO
  have hk4 : ∀ v, MeasurableSet {x : World π.U BlockLabel |
      offerNode π L φ m p ((pairEnds L m p).2 - 1) x = v} :=
    fun v => (measurableSet_gNode_eq π φ ((pairEnds L m p).2 - 1) v).preimage hO
  have hbase (a b c d : Option (ℤ × ℤ)) : Measurable (offerSel π L φ m p a b c d) := by
    rcases a with _ | ⟨gt, wt⟩ <;> rcases b with _ | ⟨gu, wu⟩ <;> rcases c with _ | ⟨gl, wl⟩ <;>
      rcases d with _ | ⟨gk, wk⟩ <;> first
        | exact measurable_const
        | exact measurable_offerBody hPF π L φ m p gt wt gu wu gl wl gk wk
  have key := measurable_select_opt2 (k₁ := fun x => primaryNode π L φ (pairEnds L m p).1 x)
    (k₂ := fun x => primaryNode π L φ (pairEnds L m p).2 x) hk1 hk2
    (F := fun a b x => offerSel π L φ m p a b
      (offerNode π L φ m p ((pairEnds L m p).1 + 1) x) (offerNode π L φ m p ((pairEnds L m p).2 -
        1) x) x)
    (fun a b => measurable_select_opt2 (k₁ := fun x => offerNode π L φ m p ((pairEnds L m p).1 + 1)
      x)
      (k₂ := fun x => offerNode π L φ m p ((pairEnds L m p).2 - 1) x) hk3 hk4
      (F := fun c d x => offerSel π L φ m p a b c d x) (fun c d => hbase a b c d))
  have heq : offerPrice π L φ m p = fun x => offerSel π L φ m p (primaryNode π L φ (pairEnds L m
    p).1 x)
      (primaryNode π L φ (pairEnds L m p).2 x) (offerNode π L φ m p ((pairEnds L m p).1 + 1) x)
      (offerNode π L φ m p ((pairEnds L m p).2 - 1) x) x :=
    funext fun x => offerPrice_eq_sel π L φ m p x
  rw [heq]
  exact key

/-- The normalized cost `U(t, u')` of the alternative path is measurable. -/
theorem measurable_offerCost {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (p : Fin 4) :
    letI := worldMeasurableSpace π.U BlockLabel
    Measurable (offerCost π L φ m p) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  exact ((measurable_offerPrice hPF π L φ m p).ereal_toReal).div_const _

end AhlbergHoffman.Strict.Improvement.OfferIndependenceAux
