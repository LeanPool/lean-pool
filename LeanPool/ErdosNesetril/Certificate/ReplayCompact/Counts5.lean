/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000

/-! Check compact canonical-key counts using verified stabilizers. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts5

/-- The checked catalogue of active masks of this size. -/
def catalogue : ReplayCatalogue 3 :=
  ⟨ReplayGraph.Masks5.masks.toList, ReplayGraph.Masks5.cover, ReplayMin.Minimum5.minimum⟩

/-- The successive parts of the canonical active mask enumeration. -/
def maskParts : List (List (ActiveMask 3)) := [maskPart0, maskPart1, maskPart2, maskPart3,
    maskPart4]
/-- The mask-order chunks of canonical pattern counts. -/
def countParts : List (List Nat) := [countPart0, countPart1, countPart2, countPart3, countPart4]

theorem masksMatch : maskParts.flatten = catalogue.masks := by
  decide +kernel

/-- The canonical pattern catalogue for the replay masks of this size. -/
def keys : List PatternKey := compactCatalogue catalogue.masks

theorem complete (T : LabelledPattern 5) (ht : T.valid) :
    serialize (⟨⟨(3 : Fin 6), T⟩, ht⟩ : Pattern) ∈ keys :=
  mem_compactCatalogue catalogue T ht

theorem countsMatch : catalogue.masks.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countParts.flatten := by
  rw [← masksMatch]
  simp only [maskParts, countParts, List.flatten_cons, List.flatten_nil, List.map_append,
    List.map_nil, partCheck0, partCheck1, partCheck2, partCheck3, partCheck4]

theorem count : keys.length = 3061 := by
  rw [keys, length_compactCatalogue, countsMatch]
  decide +kernel

end EN.Certificate.ReplayCompact.Counts5
