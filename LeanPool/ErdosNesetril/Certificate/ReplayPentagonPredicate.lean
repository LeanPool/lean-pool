/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayPentagon.Catalogue

/-! Recognize pentagon patterns with the verified lists of representative masks. -/

@[expose] public section

namespace EN.Certificate.ReplayPentagon

/-- Read the checked mask enumeration for a specified active size. -/
def masksByActiveSize : Array (List ℕ) :=
  #[(Pentagon2.masks.map Fin.val), (Pentagon3.masks.map Fin.val),
    (Pentagon4.masks.map Fin.val), (Pentagon5.masks.map Fin.val),
    (Pentagon6.masks.map Fin.val), (Pentagon7.masks.map Fin.val)]

/-- Test the canonical active mask and require the empty leaf vector. -/
def isPentagon (p : PatternKey) : Bool :=
  p.leaves.toList.all (· == 0) &&
    ((masksByActiveSize[p.activeSize - 2]?).getD []).contains p.mask

private theorem maskRecognition {n : Fin 6} (C : ReplayCatalogue n)
    (masks : List (ActiveMask n))
    (h : masks = C.masks.filter (fun m => decide (m ∈ pentagonMaskTable (n.val + 2))))
    (T : LabelledPattern (n.val + 2)) (ht : T.valid) :
    (masks.map Fin.val).contains T.mask.val = true ↔ T.mask ∈ pentagonMaskTable (n.val + 2) := by
  have hm : T.mask ∈ C.masks :=
    minMask_mem C.masks C.cover C.minimum _ (valid_mask_min T ht)
  rw [List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨m, hmem, hv⟩
    have he : m = T.mask := Fin.ext hv
    subst m
    rw [h, List.mem_filter, decide_eq_true_eq] at hmem
    exact hmem.2
  · intro hmem
    refine ⟨T.mask, ?_, rfl⟩
    exact h.symm ▸ List.mem_filter.mpr ⟨hm, decide_eq_true hmem⟩

private theorem maskTest {n : Fin 6} (T : LabelledPattern (n.val + 2)) (ht : T.valid) :
    ((masksByActiveSize[n.val]?).getD []).contains T.mask.val = true ↔
      T.mask ∈ pentagonMaskTable (n.val + 2) := by
  fin_cases n
  · exact maskRecognition Pentagon2.catalogue Pentagon2.masks Pentagon2.masks_eq T ht
  · exact maskRecognition Pentagon3.catalogue Pentagon3.masks Pentagon3.masks_eq T ht
  · exact maskRecognition Pentagon4.catalogue Pentagon4.masks Pentagon4.masks_eq T ht
  · exact maskRecognition Pentagon5.catalogue Pentagon5.masks Pentagon5.masks_eq T ht
  · exact maskRecognition Pentagon6.catalogue Pentagon6.masks Pentagon6.masks_eq T ht
  · exact maskRecognition Pentagon7.catalogue Pentagon7.masks Pentagon7.masks_eq T ht

theorem isPentagon_iff (K : Pattern) : isPentagon (serialize K) = true ↔ K ∈ P5 := by
  obtain ⟨⟨n, T⟩, ht⟩ := K
  rw [mem_P5_iff_mask]
  simp only [isPentagon, serialize, Pattern.data, Nat.add_sub_cancel, Bool.and_eq_true,
    maskTest T ht, Array.toList_ofFn, List.all_eq_true]
  apply and_congr_left
  intro _
  constructor
  · intro h i
    exact Fin.ext (beq_iff_eq.mp (h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  · intro h x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    rw [h i]
    rfl

end EN.Certificate.ReplayPentagon
