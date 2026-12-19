/-
Copyright (c) 2026 Egor Lyfar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Egor Lyfar
-/
module

public import LeanPool.HadwigerNelsonBounds.PartsRootDecisionData0
public import LeanPool.HadwigerNelsonBounds.PartsRootDecisionData1
public import LeanPool.HadwigerNelsonBounds.PartsRootDecisionData2
public import LeanPool.HadwigerNelsonBounds.PartsRootDecisionData3

/- Modified for Lean Pool to check the root subtrees separately. -/

/-!
# Complete normalized root dispatch

The 1,023-node trie has 432 leaves, one for each proper normalized coloring of
the 13-vertex 2-Golomb root. Every leaf names a separately checked Parts tree.
-/

@[expose] public section

namespace HadwigerNelsonBounds

/-- All chunks of the complete normalized root-decision trie. -/
def partsRootDecisionNodes : Array (Array PartsRootNode) := #[
  partsRootDecisionChunk0,
  partsRootDecisionChunk1,
  partsRootDecisionChunk2,
  partsRootDecisionChunk3,
  partsRootDecisionChunk4,
  partsRootDecisionChunk5,
  partsRootDecisionChunk6,
  partsRootDecisionChunk7,
  partsRootDecisionChunk8,
  partsRootDecisionChunk9,
  partsRootDecisionChunk10,
  partsRootDecisionChunk11,
  partsRootDecisionChunk12,
  partsRootDecisionChunk13,
  partsRootDecisionChunk14,
  partsRootDecisionChunk15,
]

private abbrev PartsRootCheckpoint := Option (List PartsAssignment × Nat)

private def partsRootCheckpointChild (checkpoint : PartsRootCheckpoint) (color : Fin 4) :
    PartsRootCheckpoint := do
  let (path, index) ← checkpoint
  let .branch vertex children ← partsRootNodeAt partsRootDecisionNodes index | none
  let child ← partsRootChild children color
  return (⟨vertex, color⟩ :: path, child)

private def partsRootCheckpointVerifiesB (fuel : Nat) (checkpoint : PartsRootCheckpoint) : Bool :=
  match checkpoint with
  | none => false
  | some (path, index) => PartsRootVerifiesNodeB partsRootDecisionNodes fuel path index

private def partsRootCheckpointBlocksB (checkpoint : PartsRootCheckpoint) (color : Fin 4) : Bool :=
  match checkpoint with
  | some (path, index) =>
    match partsRootNodeAt partsRootDecisionNodes index with
    | some (.branch vertex _) => PartsBlocksB path vertex color
    | _ => false
  | none => false

private theorem partsRootCheckpointVerifies_split {fuel : Nat} {checkpoint : PartsRootCheckpoint}
    (blockedZero : partsRootCheckpointBlocksB checkpoint 0 = true)
    (blockedThree : partsRootCheckpointBlocksB checkpoint 3 = true)
    (colorOne : partsRootCheckpointVerifiesB fuel (partsRootCheckpointChild checkpoint 1) = true)
    (colorTwo : partsRootCheckpointVerifiesB fuel (partsRootCheckpointChild checkpoint 2) = true) :
    partsRootCheckpointVerifiesB (fuel + 1) checkpoint = true := by
  rcases checkpoint with _ | ⟨path, index⟩
  · simp [partsRootCheckpointBlocksB] at blockedZero
  cases node : partsRootNodeAt partsRootDecisionNodes index with
  | none => simp [partsRootCheckpointBlocksB, node] at blockedZero
  | some value =>
    cases value with
    | leaf => simp [partsRootCheckpointBlocksB, node] at blockedZero
    | branch vertex children =>
      have checkChild (color : Fin 4) :
          partsRootCheckpointVerifiesB fuel
              (partsRootCheckpointChild (some (path, index)) color) =
            (match partsRootChild children color with
            | none => false
            | some child => PartsRootVerifiesNodeB partsRootDecisionNodes fuel
                (⟨vertex, color⟩ :: path) child) := by
        cases child : partsRootChild children color <;>
          simp [partsRootCheckpointChild, partsRootCheckpointVerifiesB, node, child]
      simp only [partsRootCheckpointBlocksB, node] at blockedZero blockedThree
      rw [partsRootCheckpointVerifiesB, PartsRootVerifiesNodeB, node, List.all_eq_true]
      intro color _
      fin_cases color
      · exact Bool.or_eq_true_iff.mpr (.inl blockedZero)
      · exact Bool.or_eq_true_iff.mpr (.inr ((checkChild 1).symm.trans colorOne))
      · exact Bool.or_eq_true_iff.mpr (.inr ((checkChild 2).symm.trans colorTwo))
      · exact Bool.or_eq_true_iff.mpr (.inl blockedThree)

private def partsRootCheckpoint : PartsRootCheckpoint := some (partsNormalizedRootPath, 0)

private abbrev partsRootGrandchild (first second : Fin 4) : PartsRootCheckpoint :=
  partsRootCheckpointChild (partsRootCheckpointChild partsRootCheckpoint first) second

-- The first two branch vertices both have colors 0 and 3 blocked. Check the
-- four resulting subtrees separately so their reduction caches are short-lived.
private theorem partsRootColorsOneOne_verifies :
    partsRootCheckpointVerifiesB 1022 (partsRootGrandchild 1 1) = true := by
  decide +kernel

private theorem partsRootColorsOneTwo_verifies :
    partsRootCheckpointVerifiesB 1022 (partsRootGrandchild 1 2) = true := by
  decide +kernel

private theorem partsRootColorsTwoOne_verifies :
    partsRootCheckpointVerifiesB 1022 (partsRootGrandchild 2 1) = true := by
  decide +kernel

private theorem partsRootColorsTwoTwo_verifies :
    partsRootCheckpointVerifiesB 1022 (partsRootGrandchild 2 2) = true := by
  decide +kernel

private theorem partsRootColorOne_verifies :
    partsRootCheckpointVerifiesB 1023 (partsRootCheckpointChild partsRootCheckpoint 1) = true := by
  as_aux_lemma =>
    exact partsRootCheckpointVerifies_split (fuel := 1022)
      (checkpoint := partsRootCheckpointChild partsRootCheckpoint 1)
      (by decide) (by decide) partsRootColorsOneOne_verifies partsRootColorsOneTwo_verifies

private theorem partsRootColorTwo_verifies :
    partsRootCheckpointVerifiesB 1023 (partsRootCheckpointChild partsRootCheckpoint 2) = true := by
  as_aux_lemma =>
    exact partsRootCheckpointVerifies_split (fuel := 1022)
      (checkpoint := partsRootCheckpointChild partsRootCheckpoint 2)
      (by decide) (by decide) partsRootColorsTwoOne_verifies partsRootColorsTwoTwo_verifies

theorem partsRootDecision_verifies :
    PartsRootVerifiesNodeB partsRootDecisionNodes 1024
      partsNormalizedRootPath 0 = true := by
  change partsRootCheckpointVerifiesB 1024 partsRootCheckpoint = true
  as_aux_lemma =>
    exact partsRootCheckpointVerifies_split (fuel := 1023) (checkpoint := partsRootCheckpoint)
      (by decide) (by decide) partsRootColorOne_verifies partsRootColorTwo_verifies

/-- No proper coloring of the Parts graph extends the normalized fixed root. -/
theorem no_parts_coloring_of_normalized_root {coloring : Fin 481 → Fin 4}
    (hproper : PartsProper coloring)
    (hroots : PartsExtends coloring partsNormalizedRootPath) : False := by
  exact partsRootDecision_not_colorable partsRootDecisionNodes 1023
    partsRootDecision_verifies hproper hroots

end HadwigerNelsonBounds
