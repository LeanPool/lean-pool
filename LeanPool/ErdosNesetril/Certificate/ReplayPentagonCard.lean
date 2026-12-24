/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueNodup
public import LeanPool.ErdosNesetril.Certificate.ReplayPentagonPredicate

/-! The finite list checked by the pentagon replay enumerates the set P5
without repetitions. -/

@[expose] public section

namespace EN.Certificate.ReplayPentagon

private theorem pentagonKey_fields {n : Fin 6} (masks : List (ActiveMask n))
    (k : PatternKey) (hk : k ∈ compactPentagonCatalogue masks) :
    (∃ m ∈ masks, k.mask = m.val) ∧ k.activeSize = n.val + 2 := by
  obtain ⟨m, hm, hmk⟩ := List.mem_flatMap.mp hk
  have h := (List.mem_filter.mp hmk).1
  exact ⟨⟨m, hm, compactKeysOfMask_mask m _ k h⟩, compactKeysOfMask_activeSize m _ k h⟩

private theorem pentagonPart_sound {n : Fin 6} (C : ReplayCatalogue n)
    (masks : List (ActiveMask n))
    (hmasks : masks = C.masks.filter fun m => decide (m ∈ pentagonMaskTable (n.val + 2)))
    (k : PatternKey) (hk : k ∈ compactPentagonCatalogue masks) :
    ∃ K ∈ P5, serialize K = k := by
  have hsize := (pentagonKey_fields masks k hk).2
  obtain ⟨m, hm, hmk⟩ := List.mem_flatMap.mp hk
  rw [hmasks, List.mem_filter, decide_eq_true_eq] at hm
  obtain ⟨hin, hzero⟩ := List.mem_filter.mp hmk
  have hmask := compactKeysOfMask_mask m _ k hin
  rw [compactKeysOfMask_eq _ (C.minimum _ hm.1) _ rfl] at hin
  obtain ⟨⟨⟨a, T⟩, ht⟩, _, rfl⟩ := List.mem_map.mp hin
  change a.val + 2 = n.val + 2 at hsize
  have ha : a = n := Fin.ext (Nat.add_right_cancel hsize)
  subst a
  refine ⟨⟨⟨n, T⟩, ht⟩, (mem_P5_iff_mask _).mpr ⟨?_, ?_⟩, rfl⟩
  · intro i
    simp only [serialize, Pattern.data, Array.toList_ofFn, List.all_eq_true] at hzero
    exact Fin.ext (beq_iff_eq.mp (hzero _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  · change T.mask.val = m.val at hmask
    exact (Fin.ext hmask).symm ▸ hm.2

private theorem pentagonPart_nodup {n : Fin 6} (masks : List (ActiveMask n)) (h : masks.Nodup) :
    (compactPentagonCatalogue masks).Nodup := by
  have he : compactPentagonCatalogue masks =
      (compactCatalogue masks).filter (fun k => k.leaves.toList.all (· == 0)) := by
    rw [compactCatalogue, List.filter_flatMap]
    rfl
  rw [he]
  exact (compactCatalogue_nodup masks h).filter _

private def part (n : Fin 6) : List PatternKey :=
  ([Pentagon2.keys, Pentagon3.keys, Pentagon4.keys, Pentagon5.keys, Pentagon6.keys,
    Pentagon7.keys] : List (List PatternKey))[n.val]'(by simp)

private theorem keys_eq_parts : keys = (List.finRange 6).flatMap part := by
  rw [show List.finRange 6 = [0, 1, 2, 3, 4, 5] by decide]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

private theorem partSize (n : Fin 6) (k : PatternKey) (h : k ∈ part n) :
    k.activeSize = n.val + 2 := by
  fin_cases n
  · exact (pentagonKey_fields Pentagon2.masks k h).2
  · exact (pentagonKey_fields Pentagon3.masks k h).2
  · exact (pentagonKey_fields Pentagon4.masks k h).2
  · exact (pentagonKey_fields Pentagon5.masks k h).2
  · exact (pentagonKey_fields Pentagon6.masks k h).2
  · exact (pentagonKey_fields Pentagon7.masks k h).2

private theorem partNodup (n : Fin 6) : (part n).Nodup := by
  fin_cases n
  · exact pentagonPart_nodup _ (Pentagon2.masks_eq.symm ▸ (by decide :
    Pentagon2.catalogue.masks.Nodup).filter _)
  · exact pentagonPart_nodup _ (Pentagon3.masks_eq.symm ▸
      (maskCatalogue_nodup _ _ ReplayMin.Minimum3.catalogueFingerprint
        ReplayMin.Minimum3.allDistinct).filter _)
  · exact pentagonPart_nodup _ (Pentagon4.masks_eq.symm ▸
      (maskCatalogue_nodup _ _ ReplayMin.Minimum4.catalogueFingerprint
        ReplayMin.Minimum4.allDistinct).filter _)
  · exact pentagonPart_nodup _ (Pentagon5.masks_eq.symm ▸
      (maskCatalogue_nodup _ _ ReplayMin.Minimum5.catalogueFingerprint
        ReplayMin.Minimum5.allDistinct).filter _)
  · exact pentagonPart_nodup _ (Pentagon6.masks_eq.symm ▸
      (maskCatalogue_nodup _ _ ReplayMin.Minimum6.catalogueFingerprint
        ReplayMin.Minimum6.allDistinct).filter _)
  · exact pentagonPart_nodup _ (Pentagon7.masks_eq.symm ▸
      (maskCatalogue_nodup _ _ ReplayMin.Minimum7.catalogueFingerprint
        ReplayMin.Minimum7.allDistinct).filter _)

theorem keys_nodup : keys.Nodup := by
  rw [keys_eq_parts]
  apply List.nodup_flatMap.mpr
  refine ⟨fun n _ => partNodup n, (List.nodup_finRange 6).imp ?_⟩
  intro n m hne k hkn hkm
  exact hne (Fin.ext (Nat.add_right_cancel ((partSize n k hkn).symm.trans (partSize m k hkm))))

theorem mem_keys (K : Pattern) : serialize K ∈ keys ↔ K ∈ P5 := by
  rw [keys_eq_parts]
  constructor
  · intro h
    obtain ⟨n, _, hn⟩ := List.mem_flatMap.mp h
    have hs : ∃ T ∈ P5, serialize T = serialize K := by
      fin_cases n
      · exact pentagonPart_sound _ _ Pentagon2.masks_eq _ hn
      · exact pentagonPart_sound _ _ Pentagon3.masks_eq _ hn
      · exact pentagonPart_sound _ _ Pentagon4.masks_eq _ hn
      · exact pentagonPart_sound _ _ Pentagon5.masks_eq _ hn
      · exact pentagonPart_sound _ _ Pentagon6.masks_eq _ hn
      · exact pentagonPart_sound _ _ Pentagon7.masks_eq _ hn
    obtain ⟨T, ht, he⟩ := hs
    exact serialize_injective he ▸ ht
  · rintro h
    obtain ⟨⟨n, T⟩, ht⟩ := K
    apply List.mem_flatMap.mpr
    refine ⟨n, List.mem_finRange _, ?_⟩
    fin_cases n
    · exact Pentagon2.complete T ht h
    · exact Pentagon3.complete T ht h
    · exact Pentagon4.complete T ht h
    · exact Pentagon5.complete T ht h
    · exact Pentagon6.complete T ht h
    · exact Pentagon7.complete T ht h

theorem card_pentagon : (Finset.univ.filter (fun K : Pattern => K ∈ P5)).card = 259 := by
  classical
  have hl : (Finset.univ.filter (fun K : Pattern => K ∈ P5)).image serialize = keys.toFinset := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨K, hK, rfl⟩
      exact (mem_keys K).mpr hK
    · intro hk
      rw [keys_eq_parts] at hk
      obtain ⟨n, _, hn⟩ := List.mem_flatMap.mp hk
      fin_cases n
      · exact pentagonPart_sound _ _ Pentagon2.masks_eq _ hn
      · exact pentagonPart_sound _ _ Pentagon3.masks_eq _ hn
      · exact pentagonPart_sound _ _ Pentagon4.masks_eq _ hn
      · exact pentagonPart_sound _ _ Pentagon5.masks_eq _ hn
      · exact pentagonPart_sound _ _ Pentagon6.masks_eq _ hn
      · exact pentagonPart_sound _ _ Pentagon7.masks_eq _ hn
  rw [← Finset.card_image_of_injective _ serialize_injective, hl, List.toFinset_card_of_nodup
    keys_nodup,
    count]

end EN.Certificate.ReplayPentagon
