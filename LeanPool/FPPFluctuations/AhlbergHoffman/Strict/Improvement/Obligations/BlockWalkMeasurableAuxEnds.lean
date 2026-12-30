/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkMeasurableAuxMinimizer
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferIndependenceAuxMeasure

/-!
# Helpers for `blockWalk_measurable`: the selected ends and the primary chain

Source: Part V, (9.3) and Sections 3.2, 4.3 and 9.1.

The selected cut indices `t_m` and the selection bits are measurable (the column costs are
measurable,
`OfferIndependenceAux.measurable_crossingCost`), and so are the canonical nodes (fibres of `gNode`),
the prices of the
columns, the walk of one primary column (`longPortionWalk`, `rowWalk`, `columnWalk`) and the primary
chain
(`primaryBlockWalk`: a chain of measurable column walks, selected by the two selected ends).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.BlockWalkMeasurableAux

open CrossingCostLocalAux CrossingCostAbsMeanAux OfferIndependenceAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-! ### Selection by two or four nodes -/

/-- Selecting by two measurable nodes (values of `Option (ℤ × ℤ)`) preserves measurability. -/
theorem measurable_select_nodes {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {k₁ k₂ : Ω → Option (ℤ × ℤ)} (h₁ : Measurable k₁) (h₂ : Measurable k₂)
    {G : Option (ℤ × ℤ) → Option (ℤ × ℤ) → Ω → β} (hG : ∀ a b, Measurable (G a b)) :
    Measurable (fun x => G (k₁ x) (k₂ x) x) :=
  copyMeasurable_select (k := fun x => (k₁ x, k₂ x)) (h₁.prodMk h₂)
    (F := fun b x => G b.1 b.2 x) (fun b => hG b.1 b.2)

/-- The canonical node of the primary completion is a measurable `Option (ℤ × ℤ)`. -/
theorem measurable_primaryNode (hPF : IsIIDWeights P F) (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j :
  ℤ) :
    letI := worldMeasurableSpace π.U BlockLabel
    Measurable (primaryNode π L φ j) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  refine measurable_to_countable' fun v => ?_
  exact (measurableSet_gNode_eq π φ j v).preimage (measurable_completionWorld hPF π L .primary)

/-- The canonical node of an alternative completion is a measurable `Option (ℤ × ℤ)`. -/
theorem measurable_offerNode (hPF : IsIIDWeights P F) (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ)
    (c : Fin 4) (j : ℤ) :
    letI := worldMeasurableSpace π.U BlockLabel
    Measurable (offerNode π L φ m c j) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  refine measurable_to_countable' fun v => ?_
  exact (measurableSet_gNode_eq π φ j v).preimage (measurable_completionWorld hPF π L (.offer m c))

/-! ### The selected ends -/

/-- The sum `K_{h₀}` is measurable. -/
theorem measurable_endSum (hPF : IsIIDWeights P F) (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (h₀ : ℤ) :
    letI := worldMeasurableSpace π.U BlockLabel
    Measurable (endSum π L φ h₀) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  unfold endSum
  exact Finset.measurable_sum _ fun i _ => (measurable_crossingCost hPF π L φ i).max
    measurable_const

/-- The selected cut index is measurable. -/
theorem measurable_selectedEnd (hPF : IsIIDWeights P F) (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m :
  ℤ) :
    letI := worldMeasurableSpace π.U BlockLabel
    Measurable (selectedEnd π L φ m) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  unfold selectedEnd
  exact Measurable.ite (measurableSet_le (measurable_endSum hPF π L φ _) (measurable_endSum hPF π L
    φ _))
    measurable_const measurable_const

/-- The selection bit is measurable. -/
theorem measurable_selectedBit (hPF : IsIIDWeights P F) (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m :
  ℤ) :
    letI := worldMeasurableSpace π.U BlockLabel
    Measurable (selectedBit π L φ m) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  unfold selectedBit
  exact Measurable.ite (measurableSet_le (measurable_endSum hPF π L φ _) (measurable_endSum hPF π L
    φ _))
    measurable_const measurable_const

/-- The number of the selected cut pair is measurable. -/
theorem measurable_selectedPair (hPF : IsIIDWeights P F) (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m :
  ℤ) :
    letI := worldMeasurableSpace π.U BlockLabel
    Measurable (selectedPair π L φ m) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  refine measurable_to_countable' fun c => ?_
  have : selectedPair π L φ m ⁻¹' {c} = {x | 2 * selectedBit π L φ m x + selectedBit π L φ (m + 1)
    x = c.val} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, Fin.ext_iff, selectedPair]
  rw [this]
  exact measurableSet_eq_fun (((measurable_selectedBit hPF π L φ m).const_mul 2).add
    (measurable_selectedBit hPF π L φ (m + 1))) measurable_const

/-! ### The walk of a primary column -/

/-- The walk of the forward portion of `G` between two consecutive nodes is measurable. -/
theorem measurable_longPortionWalk (hPF : IsIIDWeights P F) (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j
  : ℤ) :
    letI := worldMeasurableSpace π.U BlockLabel
    Measurable (longPortionWalk π L φ j) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  have hR : Measurable (fun x : World π.U BlockLabel =>
      (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val) :=
    (copyMeasurable_walk π _).comp (measurable_completionWorld hPF π L .primary)
  have key := measurable_select_nodes (measurable_primaryNode hPF π L φ j)
    (measurable_primaryNode hPF π L φ (j + 1))
    (G := fun a b x => match a, b with
      | some (gj, _), some (gj', _) =>
          occSegment (copyWalk π (longRoad g n) (completionWorld π L .primary x)) gj gj'
      | _, _ => none)
    (fun a b => by
      rcases a with _ | ⟨gj, wj⟩ <;> rcases b with _ | ⟨gj', wj'⟩ <;> first
        | exact measurable_const
        | exact measurable_occSegment_const hR gj gj')
  convert key using 1
  funext x
  unfold longPortionWalk
  generalize primaryNode π L φ j x = a
  generalize primaryNode π L φ (j + 1) x = b
  rcases a with _ | ⟨gj, wj⟩ <;> rcases b with _ | ⟨gj', wj'⟩ <;> rfl

/-- The body of the walk of a row, after the nodes and the minimizing crossing are fixed. -/
noncomputable def rowBody (π : RoadPair P g n) (φ : ℝ) (j wj wj' : ℤ) (a b : ℤ) (γ : AnyWalk)
    (w : World π.U (Bool × ℤ)) : Option AnyWalk :=
  (occSegment (copyWalk π (wall g n φ j) w) wj a).bind fun s₁ =>
    (occSegment (copyWalk π (wall g n φ (j + 1)) w) b wj').bind fun s₃ =>
      (s₁.append? γ).bind fun s => s.append? s₃

/-- The walk of a row is measurable. -/
theorem measurable_rowWalk (hPF : IsIIDWeights P F) (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ)
    (upper : Bool) :
    letI := worldMeasurableSpace π.U BlockLabel
    Measurable (rowWalk π L φ j upper) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  have hP := measurable_completionWorld hPF π L .primary
  have hR (c : RoadCopy (Bool × ℤ)) : Measurable (fun x : World π.U BlockLabel =>
      (copyWalk π c (completionWorld π L .primary x)).val) := (copyMeasurable_walk π _).comp hP
  have key := measurable_select_nodes (measurable_primaryNode hPF π L φ j)
    (measurable_primaryNode hPF π L φ (j + 1))
    (G := fun a b x => match a, b with
      | some (_, wj), some (_, wj') =>
          (crossingMinimizer π φ j (primaryRow j upper) (completionWorld π L .primary x)).bind fun
            t =>
            rowBody π φ j wj wj' t.1 t.2.1 ⟨_, _, t.2.2⟩ (completionWorld π L .primary x)
      | _, _ => none)
    (fun a b => by
      rcases a with _ | ⟨gj, wj⟩ <;> rcases b with _ | ⟨gj', wj'⟩ <;> first
        | exact measurable_const
        | exact measurable_bind_minimizer (π := π) (φ := φ) (j := j) (k := primaryRow j upper) hP
            (fun a b γ x => rowBody π φ j wj wj' a b γ (completionWorld π L .primary x))
            (fun a b γ => by
              unfold rowBody
              exact measurable_bind (measurable_occSegment_const (hR _) _ _) fun s₁ =>
                measurable_bind (measurable_occSegment_const (hR _) _ _) fun s₃ =>
                  measurable_const))
  convert key using 1
  funext x
  unfold rowWalk
  generalize primaryNode π L φ j x = a
  generalize primaryNode π L φ (j + 1) x = b
  generalize crossingMinimizer π φ j (primaryRow j upper) (completionWorld π L .primary x) = o
  rcases a with _ | ⟨gj, wj⟩ <;> rcases b with _ | ⟨gj', wj'⟩ <;> rcases o with _ | t <;> rfl

/-- The price `B_j` of the forward portion of `G` is measurable. -/
theorem measurable_longPrice (hPF : IsIIDWeights P F) (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) :
    letI := worldMeasurableSpace π.U BlockLabel
    Measurable (longPrice π L φ j) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  exact (measurable_gLong π φ j).comp (measurable_completionWorld hPF π L .primary)

/-- The price of a row of the column `j` is measurable. -/
theorem measurable_rowPrice (hPF : IsIIDWeights P F) (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ)
    (upper : Bool) :
    letI := worldMeasurableSpace π.U BlockLabel
    Measurable (rowPrice π L φ j upper) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  exact (measurable_gRow π φ j upper).comp (measurable_completionWorld hPF π L .primary)

/-- The walk of a primary column is measurable. -/
theorem measurable_columnWalk (hPF : IsIIDWeights P F) (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ)
  :
    letI := worldMeasurableSpace π.U BlockLabel
    Measurable (columnWalk π L φ j) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  unfold columnWalk
  exact Measurable.ite (measurableSet_le (measurable_longPrice hPF π L φ j)
      ((measurable_rowPrice hPF π L φ j false).min (measurable_rowPrice hPF π L φ j true)))
    (measurable_longPortionWalk hPF π L φ j)
    (Measurable.ite (measurableSet_le (measurable_rowPrice hPF π L φ j false)
      (measurable_rowPrice hPF π L φ j true))
      (measurable_rowWalk hPF π L φ j false) (measurable_rowWalk hPF π L φ j true))

/-- The primary chain between the selected ends is measurable. -/
theorem measurable_primaryBlockWalk (hPF : IsIIDWeights P F) (π : RoadPair P g n) (L : ℕ) (φ : ℝ)
  (m : ℤ) :
    letI := worldMeasurableSpace π.U BlockLabel
    Measurable (primaryBlockWalk π L φ m) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  unfold primaryBlockWalk
  exact copyMeasurable_select
    (k := fun x => (selectedEnd π L φ m x, selectedEnd π L φ (m + 1) x))
    ((measurable_selectedEnd hPF π L φ m).prodMk (measurable_selectedEnd hPF π L φ (m + 1)))
    (F := fun b x => chainWalk (fun i => columnWalk π L φ i x) b.1 (b.2 - b.1).toNat)
    (fun b => measurable_chainWalk (fun i x => columnWalk π L φ i x)
      (fun i => measurable_columnWalk hPF π L φ i) _ _)

end AhlbergHoffman.Strict.Improvement.BlockWalkMeasurableAux
