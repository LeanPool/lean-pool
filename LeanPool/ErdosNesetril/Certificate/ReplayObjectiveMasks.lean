/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayObjective

/-! Enumerate only masks passing the objective's adjacency tests. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

/-- List the filtered masks using the predicate on each mask directly. -/
def orderedMasksWhere {n : Fin 6} (P : ActiveMask n → Prop) [DecidablePred P] :
    List {m // m ∈ (Finset.univ.filter P : Finset (ActiveMask n))} :=
  (List.finRange _).filterMap fun m =>
    if h : P m then some ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, h⟩⟩ else none

theorem orderedMasksWhere_eq {n : Fin 6} (P : ActiveMask n → Prop) [DecidablePred P] :
    orderedMasksWhere P = orderedMasks (Finset.univ.filter P) := by
  unfold orderedMasksWhere orderedMasks
  apply List.filterMap_congr rfl
  intro m _
  by_cases hp : P m <;> simp [Finset.mem_filter, hp]

/-- Enumerate the active masks contributing to the deletion objective. -/
def replayDeletedMasks : List {m // m ∈ deletedMasks} :=
  orderedMasksWhere (n := 2) fun m =>
    maskAdj m 0 1 = true ∧ maskAdj m 2 3 = true ∧ hasCross (maskAdj m)

theorem replayDeletedMasks_eq : replayDeletedMasks = orderedMasks deletedMasks :=
  orderedMasksWhere_eq (n := 2) _

/-- Enumerate the active masks contributing to the survival objective. -/
def replaySurvivingMasks (k : Fin 3) (parents : Fin k.val → Fin 4) :
    List {m // m ∈ survivingMasks k parents} :=
  orderedMasksWhere (n := momentSize k) fun m =>
    baseAdj k m 0 1 = true ∧ baseAdj k m 2 3 = true ∧ ¬hasCross (baseAdj k m) ∧
      ∀ j, maskAdj m (basePosition k (parents j)) (boundaryPosition k j) = true ∧
        (maskAdj m (basePosition k 0) (boundaryPosition k j) = true ∨
          maskAdj m (basePosition k 1) (boundaryPosition k j) = true)

theorem replaySurvivingMasks_eq (k : Fin 3) (parents : Fin k.val → Fin 4) :
    replaySurvivingMasks k parents = orderedMasks (survivingMasks k parents) :=
  orderedMasksWhere_eq (n := momentSize k) _

/-- The labelled pattern data and exact rational coefficient of one objective input. -/
abbrev ObjectiveInput := (Fin 6 × ReplayLabel) × ℚ

/-- Project one objective summand to the numeric recipe used by the checker. -/
def objectiveInput (term : LabelTerm) : ObjectiveInput :=
  ((term.1.1, ReplayLabel.ofLabel term.1.2.data), term.2)

theorem replayObjectiveInputs_eq :
    replayObjectiveInputs = objectiveRecipe.map objectiveInput := rfl

/-- Build the labelled weighted inputs of the deletion objective. -/
def replayDeletionInputs (leaves : Fin 4 → ℕ) (fits : 4 + ∑ i, leaves i ≤ 7)
    (c : ℚ) : List ObjectiveInput :=
  replayDeletedMasks.map fun m => objectiveInput (⟨2, deletionLabel leaves fits m⟩, c)

theorem replayDeletionInputs_eq (leaves : Fin 4 → ℕ) (fits : 4 + ∑ i, leaves i ≤ 7) (c : ℚ) :
    (del leaves fits c).map objectiveInput = replayDeletionInputs leaves fits c := by
  simp only [replayDeletionInputs, replayDeletedMasks_eq, del, weightedTerms, List.map_map,
    Function.comp_def]

/-- Build the labelled weighted inputs of the survival objective. -/
def replaySurvivalInputs (k : Fin 3) (parents : Fin k.val → Fin 4) (hk : 1 ≤ k.val)
    (hp : ∀ j, parents j = 2 ∨ parents j = 3) (leaves : Fin 4 → ℕ)
    (fits : 4 + k.val + ∑ i, leaves i ≤ 7) (c : ℚ) : List ObjectiveInput :=
  (replaySurvivingMasks k parents).map fun m =>
    objectiveInput (⟨momentSize k, survivalLabel k parents hk hp leaves fits m⟩, c)

theorem replaySurvivalInputs_eq (k : Fin 3) (parents : Fin k.val → Fin 4) (hk : 1 ≤ k.val)
    (hp : ∀ j, parents j = 2 ∨ parents j = 3) (leaves : Fin 4 → ℕ)
    (fits : 4 + k.val + ∑ i, leaves i ≤ 7) (c : ℚ) :
    (surv k parents hk hp leaves fits c).map objectiveInput =
      replaySurvivalInputs k parents hk hp leaves fits c := by
  simp only [replaySurvivalInputs, replaySurvivingMasks_eq, surv, weightedTerms, List.map_map,
    Function.comp_def]

end EN.Certificate
