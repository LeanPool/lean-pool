/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000







public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008










public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019

/-! Check compact canonical-key counts using verified stabilizers. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts6

/-- The checked catalogue of active masks of this size. -/
def catalogue : ReplayCatalogue 4 :=
  ⟨ReplayGraph.Masks6.masks.toList, ReplayGraph.Masks6.cover, ReplayMin.Minimum6.minimum⟩

/-- The successive parts of the canonical active mask enumeration. -/
def maskParts : List (List (ActiveMask 4)) := [maskPart0, maskPart1, maskPart2, maskPart3,
    maskPart4, maskPart5, maskPart6, maskPart7, maskPart8, maskPart9, maskPart10, maskPart11,
    maskPart12, maskPart13, maskPart14, maskPart15, maskPart16, maskPart17, maskPart18,
    maskPart19]
/-- The mask-order chunks of canonical pattern counts. -/
def countParts : List (List Nat) := [countPart0, countPart1, countPart2, countPart3, countPart4,
    countPart5, countPart6, countPart7, countPart8, countPart9, countPart10, countPart11,
    countPart12, countPart13, countPart14, countPart15, countPart16, countPart17, countPart18,
    countPart19]

theorem masksMatch : maskParts.flatten = catalogue.masks := by
  decide +kernel

/-- The canonical pattern catalogue for the replay masks of this size. -/
def keys : List PatternKey := compactCatalogue catalogue.masks

theorem complete (T : LabelledPattern 6) (ht : T.valid) :
    serialize (⟨⟨(4 : Fin 6), T⟩, ht⟩ : Pattern) ∈ keys :=
  mem_compactCatalogue catalogue T ht

theorem countsMatch : catalogue.masks.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countParts.flatten := by
  rw [← masksMatch]
  simp only [maskParts, countParts, List.flatten_cons, List.flatten_nil, List.map_append,
    List.map_nil, partCheck0, partCheck1, partCheck2, partCheck3, partCheck4, partCheck5,
      partCheck6, partCheck7, partCheck8, partCheck9, partCheck10, partCheck11, partCheck12,
      partCheck13, partCheck14, partCheck15, partCheck16, partCheck17, partCheck18, partCheck19]

theorem count : keys.length = 12152 := by
  rw [keys, length_compactCatalogue, countsMatch]
  decide +kernel

end EN.Certificate.ReplayCompact.Counts6
