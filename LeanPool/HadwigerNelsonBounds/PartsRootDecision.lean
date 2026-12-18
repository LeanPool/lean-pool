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

-- The first two branch vertices both have colors 0 and 3 blocked. Check the
-- four resulting subtrees separately so their reduction caches are short-lived.
private theorem partsRootSubtrees_verifies {fuel index left right : Nat}
    {path : List PartsAssignment}
    (node : partsRootNodeAt partsRootDecisionNodes index =
      some (.branch 220 ![0, left + 1, right + 1, 0]))
    (blockedZero : PartsBlocksB path 220 0 = true)
    (blockedThree : PartsBlocksB path 220 3 = true)
    (colorOne : PartsRootVerifiesNodeB partsRootDecisionNodes fuel (⟨220, 1⟩ :: path) left = true)
    (colorTwo :
      PartsRootVerifiesNodeB partsRootDecisionNodes fuel (⟨220, 2⟩ :: path) right = true) :
    PartsRootVerifiesNodeB partsRootDecisionNodes (fuel + 1) path index = true := by
  rw [PartsRootVerifiesNodeB, node, List.all_eq_true]
  intro color _
  fin_cases color
  · exact Bool.or_eq_true_iff.mpr (.inl blockedZero)
  · exact Bool.or_eq_true_iff.mpr (.inr colorOne)
  · exact Bool.or_eq_true_iff.mpr (.inr colorTwo)
  · exact Bool.or_eq_true_iff.mpr (.inl blockedThree)

private theorem partsRootColorsOneOne_verifies :
    PartsRootVerifiesNodeB partsRootDecisionNodes 1022
      (⟨220, 1⟩ :: ⟨210, 1⟩ :: partsNormalizedRootPath) 2 = true := by
  decide +kernel

private theorem partsRootColorsOneTwo_verifies :
    PartsRootVerifiesNodeB partsRootDecisionNodes 1022
      (⟨220, 2⟩ :: ⟨210, 1⟩ :: partsNormalizedRootPath) 239 = true := by
  decide +kernel

private theorem partsRootColorsTwoOne_verifies :
    PartsRootVerifiesNodeB partsRootDecisionNodes 1022
      (⟨220, 1⟩ :: ⟨210, 2⟩ :: partsNormalizedRootPath) 513 = true := by
  decide +kernel

private theorem partsRootColorsTwoTwo_verifies :
    PartsRootVerifiesNodeB partsRootDecisionNodes 1022
      (⟨220, 2⟩ :: ⟨210, 2⟩ :: partsNormalizedRootPath) 786 = true := by
  decide +kernel

private theorem partsRootColorOne_verifies :
    PartsRootVerifiesNodeB partsRootDecisionNodes 1023
      (⟨210, 1⟩ :: partsNormalizedRootPath) 1 = true := by
  as_aux_lemma =>
    refine partsRootSubtrees_verifies (colorOne := partsRootColorsOneOne_verifies)
      (colorTwo := partsRootColorsOneTwo_verifies) ?_ ?_ ?_
    · rfl
    · decide
    · decide

private theorem partsRootColorTwo_verifies :
    PartsRootVerifiesNodeB partsRootDecisionNodes 1023
      (⟨210, 2⟩ :: partsNormalizedRootPath) 512 = true := by
  as_aux_lemma =>
    refine partsRootSubtrees_verifies (colorOne := partsRootColorsTwoOne_verifies)
      (colorTwo := partsRootColorsTwoTwo_verifies) ?_ ?_ ?_
    · rfl
    · decide
    · decide

theorem partsRootDecision_verifies :
    PartsRootVerifiesNodeB partsRootDecisionNodes 1024
      partsNormalizedRootPath 0 = true := by
  as_aux_lemma =>
    have rootNode : partsRootNodeAt partsRootDecisionNodes 0 =
        some (.branch 210 ![0, 2, 513, 0]) := rfl
    rw [PartsRootVerifiesNodeB, rootNode, List.all_eq_true]
    intro color _
    fin_cases color
    -- The fixed assignments block colors 0 and 3 at the root.
    · exact Bool.or_eq_true_iff.mpr (.inl (by decide))
    · exact Bool.or_eq_true_iff.mpr (.inr partsRootColorOne_verifies)
    · exact Bool.or_eq_true_iff.mpr (.inr partsRootColorTwo_verifies)
    · exact Bool.or_eq_true_iff.mpr (.inl (by decide))

/-- No proper coloring of the Parts graph extends the normalized fixed root. -/
theorem no_parts_coloring_of_normalized_root {coloring : Fin 481 → Fin 4}
    (hproper : PartsProper coloring)
    (hroots : PartsExtends coloring partsNormalizedRootPath) : False := by
  exact partsRootDecision_not_colorable partsRootDecisionNodes 1023
    partsRootDecision_verifies hproper hroots

end HadwigerNelsonBounds
