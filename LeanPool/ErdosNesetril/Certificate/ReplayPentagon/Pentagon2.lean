/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayPentagonProfile
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum2
public import LeanPool.ErdosNesetril.Certificate.ReplayPentagon.Pentagon2Part00

/-! Check canonical pattern keys for masks that admit a pentagon extension. -/

@[expose] public section

namespace EN.Certificate.ReplayPentagon.Pentagon2

/-- The checked catalogue of active masks of this size. -/
def catalogue : ReplayCatalogue 0 :=
  ⟨([0, 1] : List (ActiveMask 0)), twoVertexMaskCover, ReplayMin.Minimum2.minimum⟩

/-- The graph fingerprints aligned with the enumerated active masks. -/
def scores : List Nat := [7435764003968673010, 8257796117168255134]

theorem catalogueScores : catalogue.masks.map maskFingerprint = scores := by
  decide +kernel

theorem scoresDistinct : fingerprintDistinct scores = true := by
  decide +kernel

/-- The pentagon fingerprints, aligned with the listed masks. -/
def cycleScores : List Nat := [7435764003968673010, 8257796117168255134, 7435764003968673010,
    7435764003968673010, 8257796117168255134, 7435764003968673010, 8257796117168255134,
    7435764003968673010, 7435764003968673010, 7435764003968673010, 8257796117168255134,
    7435764003968673010, 7435764003968673010, 8257796117168255134, 7435764003968673010]

theorem cycleScoresMatch : pentagonFingerprints 0 = cycleScores := by
  decide +kernel

/-- The active masks used in this pentagon extension case. -/
def masks : List (ActiveMask 0) := [0, 1]

theorem masksMatch : pentagonMasksWith catalogue.masks scores cycleScores = masks := by
  decide +kernel

theorem masks_eq : masks = catalogue.masks.filter
    (fun m => decide (m ∈ pentagonMaskTable 2)) :=
  masksMatch.symm.trans
    (pentagonMasksWith_eq catalogue (fingerprintDistinct_sound _ _ catalogueScores scoresDistinct)
      scores cycleScores catalogueScores cycleScoresMatch)

/-- The canonical pattern keys for the masks that pass the pentagon check. -/
def keys : List PatternKey := compactPentagonCatalogue masks

theorem complete (T : LabelledPattern 2) (ht : T.valid)
    (h : (⟨⟨(0 : Fin 6), T⟩, ht⟩ : Pattern) ∈ P5) :
    serialize (⟨⟨(0 : Fin 6), T⟩, ht⟩ : Pattern) ∈ keys :=
  pentagon_mem_compactCatalogue catalogue masks masks_eq T ht h

theorem count : keys.length = 1 := by
  rw [keys, compactPentagonCatalogue_length]
  simp only [masks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    zeroCount0, zeroCount1]
  decide

end EN.Certificate.ReplayPentagon.Pentagon2
