/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueComplete
public import LeanPool.ErdosNesetril.Certificate.ReplayBacktracking
public import LeanPool.ErdosNesetril.Certificate.ReplayCompleteSeven
public import LeanPool.ErdosNesetril.Certificate.ReplayStagedMerge

/-! Replay the zero coefficients used for coverage in the same mask
partitions as the canonical pattern count. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact

/-- Enumerate the canonical pattern keys attached to the given mask chunk. -/
def keysForMaskPart {n : Fin 6} (ms : List (ActiveMask n)) : List PatternKey :=
  if h : n = 5 then h ▸ ms |>.flatMap (fun m : ActiveMask 5 =>
    if m = completeSeven then compactZeroKeysOfMask completeSeven (completeSevenShortPerms.map
      compactAction)
    else compactZeroKeysOfMask m ((backtrackImages m).map fun ps => ⟨ps, #[]⟩))
  else compactCatalogue ms

theorem keysForMaskPart_eq {n : Fin 6} (ms : List (ActiveMask n)) :
    keysForMaskPart ms = compactCatalogue ms := by
  unfold keysForMaskPart
  split <;> rename_i h
  · subst n
    unfold compactCatalogue
    apply List.flatMap_congr
    intro m _
    split <;> rename_i hm
    · subst m
      exact completeSeven_compactKeys.symm
    · exact (compactKeysOfMask_seven_backtrack m).symm
  · rfl

/-- The canonical key catalogue split into the checked enumeration chunks. -/
def keyChunks : List (List PatternKey) :=
  Counts2.maskParts.map keysForMaskPart ++ Counts3.maskParts.map keysForMaskPart ++
    Counts4.maskParts.map keysForMaskPart ++ Counts5.maskParts.map keysForMaskPart ++
      Counts6.maskParts.map keysForMaskPart ++ Counts7.maskParts.map keysForMaskPart

private theorem flatten_keysForMaskPart {n : Fin 6} (parts : List (List (ActiveMask n))) :
    (parts.map keysForMaskPart).flatten = compactCatalogue parts.flatten := by
  induction parts with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons, keysForMaskPart_eq, ih]
    exact (List.flatMap_append ..).symm

theorem keyChunks_flatten : keyChunks.flatten = allKeys := by
  simp only [keyChunks, List.flatten_append, flatten_keysForMaskPart, Counts2.masksMatch,
    Counts3.masksMatch, Counts4.masksMatch, Counts5.masksMatch, Counts6.masksMatch,
      Counts7.masksMatch]
  rw [allKeys, show List.finRange 6 = [0, 1, 2, 3, 4, 5] by decide]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rfl

/-- The same key chunks with a zero rational coefficient at each key. -/
def zeroChunks : List ReplayTerms := keyChunks.map zeroReplayRows

theorem zeroChunks_flatten : zeroChunks.flatten = zeroReplayRows allKeys := by
  rw [← keyChunks_flatten, zeroChunks]
  induction keyChunks with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, List.flatten_cons, ih, zeroReplayRows,
    List.map_append]

theorem zeroChunks_reverse_perm : zeroChunks.reverse.flatten.Perm (zeroReplayRows allKeys) := by
  rw [← zeroChunks_flatten]
  exact (List.reverse_perm _).flatten

theorem range_getD {α : Type*} (xs : List α) (fallback : α) :
    ((List.range xs.length).map fun i => xs[i]?.getD fallback) = xs := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < xs.length
  · simp [hi]
  · simp [hi]

theorem zeroChunks_source (n : ℕ) (hn : zeroChunks.length = n) :
    (List.range n).map (fun i => zeroChunks.reverse[i]?.getD []) = zeroChunks.reverse := by
  rw [← hn]
  simpa only [List.length_reverse] using range_getD zeroChunks.reverse []

theorem replayCoefficientsEq_perm {u v : ReplayTerms} (h : u.Perm v) :
    ReplayCoefficientsEq u v := by
  intro p
  unfold sparseCoefficient
  exact (h.map _).sum_eq

theorem replaySameKeys_perm {u v : ReplayTerms} (h : u.Perm v) :
    ReplaySameKeys u v := fun _ => (h.map Prod.fst).mem_iff

theorem replayCoefficientsEq_append_zeroParts (u source : ReplayTerms)
    (h : source.Perm (zeroReplayRows allKeys)) : ReplayCoefficientsEq u (u ++ source) :=
  (replayCoefficientsEq_append_zeroRows u allKeys).trans
    ((ReplayCoefficientsEq.refl u).append (replayCoefficientsEq_perm h.symm))

end EN.Certificate.ReplayCompact
