/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts3
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts4
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts5
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueNodup
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingWitness

/-! Assemble the complete checked catalogue and count the finite pattern type. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact

/-- Read the canonical pattern keys for the specified active size. -/
def keysAt (n : Fin 6) : List PatternKey :=
  ([Counts2.keys, Counts3.keys, Counts4.keys, Counts5.keys, Counts6.keys,
    Counts7.keys] : List (List PatternKey))[n.val]'(by simp)

/-- The canonical pattern keys for all supported active sizes. -/
def allKeys : List PatternKey := (List.finRange 6).flatMap keysAt

private theorem compactCatalogue_size {n : Fin 6} (C : ReplayCatalogue n)
    (k : PatternKey) (h : k ∈ compactCatalogue C.masks) : k.activeSize = n.val + 2 := by
  obtain ⟨m, _, hm⟩ := List.mem_flatMap.mp h
  exact compactKeysOfMask_activeSize m _ k hm

private theorem keysAt_size (n : Fin 6) (k : PatternKey) (h : k ∈ keysAt n) :
    k.activeSize = n.val + 2 := by
  fin_cases n
  · exact compactCatalogue_size Counts2.catalogue k h
  · exact compactCatalogue_size Counts3.catalogue k h
  · exact compactCatalogue_size Counts4.catalogue k h
  · exact compactCatalogue_size Counts5.catalogue k h
  · exact compactCatalogue_size Counts6.catalogue k h
  · exact compactCatalogue_size Counts7.catalogue k h

private theorem keysAt_nodup (n : Fin 6) : (keysAt n).Nodup := by
  fin_cases n
  · exact compactCatalogue_nodup _ (by decide : Counts2.catalogue.masks.Nodup)
  · exact compactCatalogue_nodup _ (maskCatalogue_nodup _ _
      ReplayMin.Minimum3.catalogueFingerprint ReplayMin.Minimum3.allDistinct)
  · exact compactCatalogue_nodup _ (maskCatalogue_nodup _ _
      ReplayMin.Minimum4.catalogueFingerprint ReplayMin.Minimum4.allDistinct)
  · exact compactCatalogue_nodup _ (maskCatalogue_nodup _ _
      ReplayMin.Minimum5.catalogueFingerprint ReplayMin.Minimum5.allDistinct)
  · exact compactCatalogue_nodup _ (maskCatalogue_nodup _ _
      ReplayMin.Minimum6.catalogueFingerprint ReplayMin.Minimum6.allDistinct)
  · exact compactCatalogue_nodup _ (maskCatalogue_nodup _ _
      ReplayMin.Minimum7.catalogueFingerprint ReplayMin.Minimum7.allDistinct)

theorem allKeys_nodup : allKeys.Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun n _ => keysAt_nodup n, (List.nodup_finRange 6).imp ?_⟩
  intro n m hne k hkn hkm
  exact hne (Fin.ext (Nat.add_right_cancel ((keysAt_size n k hkn).symm.trans (keysAt_size m k
    hkm))))

theorem allKeys_complete (K : Pattern) : serialize K ∈ allKeys := by
  obtain ⟨⟨n, T⟩, ht⟩ := K
  apply List.mem_flatMap.mpr
  refine ⟨n, List.mem_finRange _, ?_⟩
  fin_cases n
  · exact Counts2.complete T ht
  · exact Counts3.complete T ht
  · exact Counts4.complete T ht
  · exact Counts5.complete T ht
  · exact Counts6.complete T ht
  · exact Counts7.complete T ht

theorem allKeys_sound (k : PatternKey) (h : k ∈ allKeys) : ∃ K, serialize K = k := by
  obtain ⟨n, _, hn⟩ := List.mem_flatMap.mp h
  fin_cases n
  · exact compactCatalogue_sound Counts2.catalogue k hn
  · exact compactCatalogue_sound Counts3.catalogue k hn
  · exact compactCatalogue_sound Counts4.catalogue k hn
  · exact compactCatalogue_sound Counts5.catalogue k hn
  · exact compactCatalogue_sound Counts6.catalogue k hn
  · exact compactCatalogue_sound Counts7.catalogue k hn

private theorem appendCount {u v : List PatternKey} {a b : ℕ}
    (hu : u.length = a) (hv : v.length = b) : (u ++ v).length = a + b :=
  List.length_append.trans (congrArg₂ Nat.add hu hv)

theorem allKeys_count : allKeys.length = 47903 := by
  rw [allKeys, show List.finRange 6 = [0, 1, 2, 3, 4, 5] by decide]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact appendCount Counts2.count (appendCount Counts3.count (appendCount Counts4.count
    (appendCount Counts5.count (appendCount Counts6.count Counts7.count))))

theorem card_pattern : Fintype.card Pattern = 47903 := by
  classical
  have hl : (Finset.univ : Finset Pattern).image serialize = allKeys.toFinset := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset]
    exact ⟨fun ⟨K, hK⟩ => hK ▸ allKeys_complete K, allKeys_sound k⟩
  rw [Fintype.card, ← Finset.card_image_of_injective _ serialize_injective, hl,
    List.toFinset_card_of_nodup allKeys_nodup, allKeys_count]

end EN.Certificate.ReplayCompact
