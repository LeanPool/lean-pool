/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayPentagonProfile
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayPentagon.Pentagon2Part00

/-! Check canonical pattern keys for masks that admit a pentagon extension. -/


@[expose] public section

namespace EN.Certificate.ReplayPentagon.Pentagon4

/-- The checked catalogue of active masks of this size. -/
def catalogue : ReplayCatalogue 2 :=
  ⟨ReplayGraph.Masks4.masks.toList, ReplayGraph.Masks4.cover, ReplayMin.Minimum4.minimum⟩

/-- The graph fingerprints aligned with the enumerated active masks. -/
def scores : List Nat := ReplayMin.Minimum4.fingerprintPieces.flatten

theorem catalogueScores : catalogue.masks.map maskFingerprint = scores :=
  ReplayMin.Minimum4.catalogueFingerprint

theorem scoresDistinct : fingerprintDistinct scores = true :=
  ReplayMin.Minimum4.allDistinct

/-- The pentagon fingerprints, aligned with the listed masks. -/
def cycleScores : List Nat := [28821549581387987220, 22062250054259885342, 28821549581387987220,
    28821549581387987220, 22062250054259885342, 23296252462645579656, 22062250054259885342,
    24515885085940784414, 23296252462645579656, 28821549581387987220, 29180973633461149276,
    24515885085940784414, 28821549581387987220, 22062250054259885342, 23296252462645579656,
    22062250054259885342, 23296252462645579656, 24515885085940784414, 22062250054259885342,
    22062250054259885342, 21023488583763441598, 21023488583763441598, 29180973633461149276,
    21023488583763441598, 22062250054259885342, 28821549581387987220, 24515885085940784414,
    29180973633461149276, 24515885085940784414, 21023488583763441598, 24515885085940784414,
    28821549581387987220, 22062250054259885342, 23296252462645579656, 22062250054259885342,
    28821549581387987220, 22062250054259885342, 28821549581387987220, 28821549581387987220,
    23296252462645579656, 22062250054259885342, 24515885085940784414, 28821549581387987220,
    29180973633461149276, 28821549581387987220, 22062250054259885342, 23296252462645579656,
    24515885085940784414, 22062250054259885342, 21023488583763441598, 29180973633461149276,
    28821549581387987220, 24515885085940784414, 24515885085940784414, 28821549581387987220,
    28821549581387987220, 22062250054259885342, 28821549581387987220, 23296252462645579656,
    22062250054259885342, 28821549581387987220, 22062250054259885342, 23296252462645579656,
    22062250054259885342, 28821549581387987220, 28821549581387987220, 22062250054259885342,
    23296252462645579656, 22062250054259885342, 28821549581387987220]

theorem cycleScoresMatch : pentagonFingerprints 2 = cycleScores := by
  decide +kernel

/-- The active masks used in this pentagon extension case. -/
def masks : List (ActiveMask 2) := [0, 1, 3, 7, 13, 30]

theorem masksMatch : pentagonMasksWith catalogue.masks scores cycleScores = masks := by
  decide +kernel

theorem masks_eq : masks = catalogue.masks.filter
    (fun m => decide (m ∈ pentagonMaskTable 4)) :=
  masksMatch.symm.trans
    (pentagonMasksWith_eq catalogue (fingerprintDistinct_sound _ _ catalogueScores scoresDistinct)
      scores cycleScores catalogueScores cycleScoresMatch)

/-- The canonical pattern keys for the masks that pass the pentagon check. -/
def keys : List PatternKey := compactPentagonCatalogue masks

theorem complete (T : LabelledPattern 4) (ht : T.valid)
    (h : (⟨⟨(2 : Fin 6), T⟩, ht⟩ : Pattern) ∈ P5) :
    serialize (⟨⟨(2 : Fin 6), T⟩, ht⟩ : Pattern) ∈ keys :=
  pentagon_mem_compactCatalogue catalogue masks masks_eq T ht h

theorem count : keys.length = 9 := by
  rw [keys, compactPentagonCatalogue_length]
  simp only [masks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    zeroCount0, zeroCount1, zeroCount2, zeroCount3, zeroCount4, zeroCount5]
  decide

end EN.Certificate.ReplayPentagon.Pentagon4
