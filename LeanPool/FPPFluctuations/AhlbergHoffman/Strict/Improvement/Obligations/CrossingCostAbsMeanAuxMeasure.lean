/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostAbsMeanAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GridJourneyMeasurableAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkMeasurableAux

/-!
# Helpers for `crossingCost_abs_mean`: measurability of the column cost in the grid world

Source: Part V, Section 9.1 ("the minimum of three measurable prices"). In a world of the grid roads
the cost of the
column `j` is `gCost = β⁻¹ (min (gLong, gRow false, gRow true)).toReal` (`CrossingCostLocalAux`).
The two canonical
nodes `c_j, c_{j+1}` have measurable fibres (`measurableSet_crossingVertex_eq`), and once they are
fixed each of the three
prices is a measurable function: the corrected costs and gauges at fixed occurrences
(`LinkMeasurableAux.gauge`), the
forward excess, and the link (`LinkMeasurableAux.measurable_link`). Selecting by the countably many
values of the pair
of nodes keeps measurability, so the minimum of the three `EReal` prices and its real part are
measurable.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.CrossingCostAbsMeanAux

open CrossingCostLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- Selecting by two random nodes with measurable fibres preserves measurability. -/
theorem measurable_select_opt2 {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {k₁ k₂ : Ω → Option (ℤ × ℤ)} (h₁ : ∀ v, MeasurableSet {x | k₁ x = v})
    (h₂ : ∀ v, MeasurableSet {x | k₂ x = v})
    {F : Option (ℤ × ℤ) → Option (ℤ × ℤ) → Ω → α} (hF : ∀ a b, Measurable (F a b)) :
    Measurable (fun x => F (k₁ x) (k₂ x) x) := by
  let _ : MeasurableSpace (Option (ℤ × ℤ)) := ⊤
  have _ : MeasurableSingletonClass (Option (ℤ × ℤ)) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hk₁ : Measurable k₁ := measurable_to_countable' h₁
  have hk₂ : Measurable k₂ := measurable_to_countable' h₂
  exact copyMeasurable_select (k := fun x => (k₁ x, k₂ x)) (hk₁.prodMk hk₂)
    (F := fun b x => F b.1 b.2 x) (fun b => hF b.1 b.2)

/-- The fibres of the node of the column `j` are measurable. -/
theorem measurableSet_gNode_eq (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (v : Option (ℤ × ℤ)) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    MeasurableSet {x : World π.U (Bool × ℤ) | gNode π φ j x = v} :=
  measurableSet_crossingVertex_eq π _ _ _ v

/-- The price `B_j` of the forward portion of `G` is measurable. -/
theorem measurable_gLong (π : RoadPair P g n) (φ : ℝ) (j : ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (gLong π φ j) := by
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  have hF := measurable_select_opt2 (k₁ := gNode π φ j) (k₂ := gNode π φ (j + 1))
    (measurableSet_gNode_eq π φ j) (measurableSet_gNode_eq π φ (j + 1))
    (F := fun a b x => match a, b with
      | some (gj, wj), some (gj', wj') => ((longReal π φ j x gj wj gj' wj' : ℝ) : EReal)
      | _, _ => ⊤)
    (fun a b => by
      rcases a with _ | ⟨gj, wj⟩ <;> rcases b with _ | ⟨gj', wj'⟩ <;> first
        | exact measurable_const
        | exact (((copyMeasurable_forward f.h n measurable_fst (copyMeasurable_walk π _)
            measurable_const measurable_const).add
              (LinkMeasurableAux.gauge π _ measurable_const)).sub
              (LinkMeasurableAux.gauge π _ measurable_const)).coe_real_ereal)
  convert hF using 1
  funext x
  unfold gLong
  generalize gNode π φ j x = a
  generalize gNode π φ (j + 1) x = b
  rcases a with _ | ⟨gj, wj⟩ <;> rcases b with _ | ⟨gj', wj'⟩ <;> rfl

/-- The price of a row of the column `j` is measurable. -/
theorem measurable_gRow (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (upper : Bool) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (gRow π φ j upper) := by
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  have hc (i : ℤ) : Measurable (wallCenter π φ i (primaryRow j upper)) :=
    Roads.measurable_cutParameter (copyMeasurable_walk π (gridRoad g n φ (true, i))) _
  have hF := measurable_select_opt2 (k₁ := gNode π φ j) (k₂ := gNode π φ (j + 1))
    (measurableSet_gNode_eq π φ j) (measurableSet_gNode_eq π φ (j + 1))
    (F := fun a b x => match a, b with
      | some (_, wj), some (_, wj') =>
          (correctedCost π (wall g n φ j) x (wj : ℝ) (wallCenter π φ j (primaryRow j upper) x) :
            EReal) +
            link π φ j (primaryRow j upper) x +
            (correctedCost π (wall g n φ (j + 1)) x
              (wallCenter π φ (j + 1) (primaryRow j upper) x) (wj' : ℝ) : EReal)
      | _, _ => ⊤)
    (fun a b => by
      rcases a with _ | ⟨gj, wj⟩ <;> rcases b with _ | ⟨gj', wj'⟩ <;> first
        | exact measurable_const
        | exact (((LinkMeasurableAux.corrected π _ measurable_const (hc j)).coe_real_ereal).add
            (LinkMeasurableAux.measurable_link π φ j (primaryRow j upper))).add
            (LinkMeasurableAux.corrected π _ (hc (j + 1)) measurable_const).coe_real_ereal)
  convert hF using 1
  funext x
  unfold gRow
  generalize gNode π φ j x = a
  generalize gNode π φ (j + 1) x = b
  rcases a with _ | ⟨gj, wj⟩ <;> rcases b with _ | ⟨gj', wj'⟩ <;> rfl

/-- The normalized cost of the column `j` in the grid world is measurable. -/
theorem measurable_gCost (π : RoadPair P g n) (φ : ℝ) (j : ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (gCost π φ j) := by
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  unfold gCost
  exact (((measurable_gLong π φ j).min ((measurable_gRow π φ j false).min
    (measurable_gRow π φ j true))).ereal_toReal).div_const _

end AhlbergHoffman.Strict.Improvement.CrossingCostAbsMeanAux
