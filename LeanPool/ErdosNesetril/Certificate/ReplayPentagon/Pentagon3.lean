/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayPentagonProfile
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayPentagon.Pentagon2Part00

/-! Check canonical pattern keys for masks that admit a pentagon extension. -/

@[expose] public section

namespace EN.Certificate.ReplayPentagon.Pentagon3

/-- The checked catalogue of active masks of this size. -/
def catalogue : ReplayCatalogue 1 :=
  ⟨ReplayGraph.Masks3.masks.toList, ReplayGraph.Masks3.cover, ReplayMin.Minimum3.minimum⟩

/-- The graph fingerprints aligned with the enumerated active masks. -/
def scores : List Nat := ReplayMin.Minimum3.fingerprintPieces.flatten

theorem catalogueScores : catalogue.masks.map maskFingerprint = scores :=
  ReplayMin.Minimum3.catalogueFingerprint

theorem scoresDistinct : fingerprintDistinct scores = true :=
  ReplayMin.Minimum3.allDistinct

/-- The pentagon fingerprints, aligned with the listed masks. -/
def cycleScores : List Nat := [16384904095996999965, 12954590462367577933, 16384904095996999965,
    16384904095996999965, 12954590462367577933, 12954590462367577933, 12954590462367577933,
    16975632178633372055, 12954590462367577933, 16384904095996999965, 16975632178633372055,
    16975632178633372055, 16384904095996999965, 12954590462367577933, 12954590462367577933,
    16384904095996999965, 12954590462367577933, 16384904095996999965, 16384904095996999965,
    12954590462367577933, 12954590462367577933, 16975632178633372055, 16384904095996999965,
    16975632178633372055, 16384904095996999965, 16384904095996999965, 12954590462367577933,
    16384904095996999965, 12954590462367577933, 12954590462367577933, 16384904095996999965,
    16384904095996999965, 12954590462367577933, 12954590462367577933, 16384904095996999965]

theorem cycleScoresMatch : pentagonFingerprints 1 = cycleScores := by
  decide +kernel

/-- The active masks used in this pentagon extension case. -/
def masks : List (ActiveMask 1) := [0, 1, 3]

theorem masksMatch : pentagonMasksWith catalogue.masks scores cycleScores = masks := by
  decide +kernel

theorem masks_eq : masks = catalogue.masks.filter
    (fun m => decide (m ∈ pentagonMaskTable 3)) :=
  masksMatch.symm.trans
    (pentagonMasksWith_eq catalogue (fingerprintDistinct_sound _ _ catalogueScores scoresDistinct)
      scores cycleScores catalogueScores cycleScoresMatch)

/-- The canonical pattern keys for the masks that pass the pentagon check. -/
def keys : List PatternKey := compactPentagonCatalogue masks

theorem complete (T : LabelledPattern 3) (ht : T.valid)
    (h : (⟨⟨(1 : Fin 6), T⟩, ht⟩ : Pattern) ∈ P5) :
    serialize (⟨⟨(1 : Fin 6), T⟩, ht⟩ : Pattern) ∈ keys :=
  pentagon_mem_compactCatalogue catalogue masks masks_eq T ht h

theorem count : keys.length = 2 := by
  rw [keys, compactPentagonCatalogue_length]
  simp only [masks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    zeroCount0, zeroCount1, zeroCount2]
  decide

end EN.Certificate.ReplayPentagon.Pentagon3
