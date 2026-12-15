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

-- Check each of the two root subtrees separately so the kernel can release
-- the reduction cache after each check.
private theorem partsRootColorOne_verifies :
    PartsRootVerifiesNodeB partsRootDecisionNodes 1023
      (⟨210, 1⟩ :: partsNormalizedRootPath) 1 = true := by
  decide +kernel

private theorem partsRootColorTwo_verifies :
    PartsRootVerifiesNodeB partsRootDecisionNodes 1023
      (⟨210, 2⟩ :: partsNormalizedRootPath) 512 = true := by
  decide +kernel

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
