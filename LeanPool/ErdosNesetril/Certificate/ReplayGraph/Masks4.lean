/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogue
public import LeanPool.ErdosNesetril.Certificate.ReplayGraph.Masks3

/-! Check the listed graph masks and representatives of their relabelling classes. -/

@[expose] public section

namespace EN.Certificate.ReplayGraph.Masks4


/-- The canonical representatives of the active graphs of this size. -/
def masks : Array (ActiveMask 2) := #[0, 1, 3, 7, 11, 12, 13, 15, 30, 31, 63]

/-- The partitions of the smaller masks used to extend the enumeration by one vertex. -/
def oldParts : List (List (ActiveMask 1)) := [[0, 1, 3, 7]]

theorem oldParts_eq : oldParts.flatten = Masks3.masks.toList := by decide +kernel

/-- The checked relabeling witnesses stored with local entry 0. -/
def witnesses0 : List MaskWitness := [
  ⟨0, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩⟩,   ⟨1, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩⟩,   ⟨1, ⟨#[1, 3, 0,
    2], #[2, 0, 3, 1]⟩⟩,   ⟨2, ⟨#[3, 0, 1, 2], #[1, 2, 3, 0]⟩⟩,
  ⟨1, ⟨#[2, 3, 0, 1], #[2, 3, 0, 1]⟩⟩,   ⟨2, ⟨#[3, 0, 2, 1], #[1, 3, 2, 0]⟩⟩,   ⟨2, ⟨#[3, 1, 2,
    0], #[3, 1, 2, 0]⟩⟩,   ⟨3, ⟨#[3, 0, 1, 2], #[1, 2, 3, 0]⟩⟩,
  ⟨1, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩⟩,   ⟨2, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩⟩,   ⟨2, ⟨#[1, 0, 3,
    2], #[1, 0, 3, 2]⟩⟩,   ⟨4, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩⟩,
  ⟨5, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩⟩,   ⟨6, ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩⟩,   ⟨6, ⟨#[1, 3, 2,
    0], #[3, 0, 2, 1]⟩⟩,   ⟨7, ⟨#[3, 0, 1, 2], #[1, 2, 3, 0]⟩⟩,
  ⟨2, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩⟩,   ⟨3, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩⟩,   ⟨6, ⟨#[0, 1, 3,
    2], #[0, 1, 3, 2]⟩⟩,   ⟨7, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩⟩,
  ⟨6, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩⟩,   ⟨7, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩⟩,   ⟨8, ⟨#[1, 2, 0,
    3], #[2, 0, 1, 3]⟩⟩,   ⟨9, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩⟩,
  ⟨4, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩⟩,   ⟨7, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩⟩,   ⟨7, ⟨#[1, 0, 2,
    3], #[1, 0, 2, 3]⟩⟩,   ⟨9, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩⟩,
  ⟨7, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩⟩,   ⟨9, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩⟩,   ⟨9, ⟨#[1, 2, 0,
    3], #[2, 0, 1, 3]⟩⟩,   ⟨10, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩⟩
]

theorem check0 : maskCatalogueOK masks
    (extensionMasks (n := 1) (by decide) [0, 1, 3, 7]) witnesses0 = true := by
  decide +kernel

theorem checks : List.Forall₂ (fun cs ws => maskCatalogueOK masks cs ws = true)
    (oldParts.map (extensionMasks (n := 1) (by decide))) [witnesses0] := by
  unfold oldParts
  simp only [List.map_cons, List.map_nil]
  refine List.Forall₂.cons check0 ?_
  exact List.Forall₂.nil

theorem cover : MaskCover masks.toList := by
  apply maskCatalogueChunks_cover masks _ _ _ checks
  rw [← extensionMasks_flatten, oldParts_eq]
  exact extensionMasks_cover (n := 1) (by decide) _ Masks3.cover

end EN.Certificate.ReplayGraph.Masks4
