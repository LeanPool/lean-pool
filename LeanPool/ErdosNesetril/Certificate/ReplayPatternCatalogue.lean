/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayStabilizer
public import LeanPool.ErdosNesetril.Certificate.ReplayHeadExtension

/-! Assemble independently computed slices of the canonical pattern catalogue. -/

@[expose] public section

namespace EN.Certificate

/-- A proved graph catalogue at a fixed active size. -/
structure ReplayCatalogue (n : Fin 6) where
  /-- The canonical active graph masks in enumeration order. -/
  masks : List (ActiveMask n)
  cover : MaskCover masks
  minimum : ∀ m ∈ masks, ∀ p, m ≤ permuteMask m p

/-- A consecutive interval of masks in a graph catalogue. -/
structure ReplayMaskSlice where
  /-- The first index of the interval in the enumeration. -/
  start : ℕ
  /-- The number of consecutive masks requested. -/
  length : ℕ

/-- Read a consecutive interval of masks from the canonical catalogue. -/
def masksInSlice {n : Fin 6} (catalogue : ReplayCatalogue n) (slice : ReplayMaskSlice) :
    List (ActiveMask n) := (catalogue.masks.drop slice.start).take slice.length

theorem mem_masksInSlice {n : Fin 6} (catalogue : ReplayCatalogue n) (slice : ReplayMaskSlice)
    {m : ActiveMask n} (h : m ∈ masksInSlice catalogue slice) : m ∈ catalogue.masks :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

/-- Enumerate valid canonical patterns on the active masks in one slice. -/
def patternsInSlice {n : Fin 6} (catalogue : ReplayCatalogue n) (slice : ReplayMaskSlice) : List
    Pattern :=
  fastPatternsAt (masksInSlice catalogue slice) (fun m hm => catalogue.minimum m
    (mem_masksInSlice catalogue slice hm))

/-- Concatenate the pattern enumerations of the specified catalogue slices. -/
def patternsInSlices {n : Fin 6} (catalogue : ReplayCatalogue n) (slices : List ReplayMaskSlice) :
    List Pattern := slices.flatMap (patternsInSlice catalogue)

theorem mem_patternsInSlices {n : Fin 6} (catalogue : ReplayCatalogue n) (slices : List
    ReplayMaskSlice)
    (hcover : (slices.map (masksInSlice catalogue)).flatten = catalogue.masks)
    (T : LabelledPattern (n.val + 2)) (ht : T.valid) :
    (⟨⟨n, T⟩, ht⟩ : Pattern) ∈ patternsInSlices catalogue slices := by
  have hm : T.mask ∈ catalogue.masks := minMask_mem catalogue.masks catalogue.cover
    catalogue.minimum T.mask (valid_mask_min T ht)
  rw [← hcover] at hm
  obtain ⟨ms, hms, hmem⟩ := List.mem_flatten.mp hm
  obtain ⟨slice, hslice, rfl⟩ := List.mem_map.mp hms
  refine List.mem_flatMap.mpr ⟨slice, hslice, ?_⟩
  exact List.mem_flatMap.mpr ⟨⟨T.mask, hmem⟩, List.mem_attach _ _, mem_patternsOfMask T ht _ _ _⟩

theorem length_patternsInSlices {n : Fin 6} (catalogue : ReplayCatalogue n) (slices : List
    ReplayMaskSlice) :
    (patternsInSlices catalogue slices).length = (slices.map fun s => (patternsInSlice catalogue
      s).length).sum := by
  unfold patternsInSlices
  induction slices with
  | nil => rfl
  | cons s ss ih => simp only [List.flatMap_cons, List.length_append, List.map_cons,
    List.sum_cons, ih]

end EN.Certificate
