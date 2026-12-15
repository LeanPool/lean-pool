/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Separation.Basic

/-!
# An adjunction over a closed discrete set

A family of copies of a space is attached to a common space along specified
maps of its ports. The topology is final for the copies and the common space.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Function Topology

namespace TopologyByExample

/-- Attach copies of `Y`, indexed by `B`, to `Z` along the specified maps on `P`. -/
inductive PortAdjunction (B Z : Type*) {Y : Type*} (P : Set Y) (attach : B → P → Z)
  /-- A point of the common space. -/
  | spine (z : Z)
  /-- A point outside the ports in one copy. -/
  | bulk (b : B) (y : ↥Pᶜ)

namespace PortAdjunction

variable {B Z Y : Type*} {P : Set Y} {attach : B → P → Z}

local notation "W" => PortAdjunction B Z P attach

/-- The map from one of the copies into the adjunction. -/
def copy (b : B) (y : Y) : W := by
  classical
  exact if h : y ∈ P then spine (attach b ⟨y, h⟩) else bulk b ⟨y, h⟩

@[simp] theorem copy_port (b : B) (p : P) :
    copy (attach := attach) b p.val = spine (attach b p) := by simp [copy, p.property]

@[simp] theorem copy_nonport (b : B) (y : ↥Pᶜ) :
    copy (attach := attach) b y.val = bulk b y := by simp [copy, show y.val ∉ P from y.property]

variable [TopologicalSpace Z] [TopologicalSpace Y]

instance : TopologicalSpace W where
  IsOpen s := IsOpen (spine ⁻¹' s) ∧ ∀ b, IsOpen (copy b ⁻¹' s)
  isOpen_univ := ⟨isOpen_univ, fun _ ↦ isOpen_univ⟩
  isOpen_inter _ _ hs ht := ⟨hs.1.inter ht.1, fun b ↦ (hs.2 b).inter (ht.2 b)⟩
  isOpen_sUnion S hS := by
    constructor
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun s hs ↦ (hS s hs).1
    · intro b
      rw [preimage_sUnion]
      exact isOpen_biUnion fun s hs ↦ (hS s hs).2 b

/-- Openness can be tested on the common space and on each copy. -/
theorem isOpen_iff {s : Set W} :
    IsOpen s ↔ IsOpen (spine ⁻¹' s) ∧ ∀ b, IsOpen (copy b ⁻¹' s) := Iff.rfl

/-- Closedness can be tested on the same pieces. -/
theorem isClosed_iff {s : Set W} :
    IsClosed s ↔ IsClosed (spine ⁻¹' s) ∧ ∀ b, IsClosed (copy b ⁻¹' s) := by
  simp only [← isOpen_compl_iff, ← preimage_compl]
  rfl

/-- Inclusion of the common space is continuous. -/
@[fun_prop] theorem continuous_spine : Continuous (spine : Z → W) :=
  continuous_def.mpr fun _ hs ↦ hs.1

/-- Inclusion of each copy is continuous. -/
@[fun_prop] theorem continuous_copy (b : B) : Continuous (copy (attach := attach) b) :=
  continuous_def.mpr fun _ hs ↦ hs.2 b

/-- The universal property of the final topology. -/
theorem continuous_iff {T : Type*} [TopologicalSpace T] {f : W → T} :
    Continuous f ↔ Continuous (f ∘ spine) ∧ ∀ b, Continuous (f ∘ copy b) where
  mp h := ⟨h.comp continuous_spine, fun b ↦ h.comp (continuous_copy b)⟩
  mpr h := continuous_def.mpr fun _ hs ↦
    ⟨hs.preimage h.1, fun b ↦ hs.preimage (h.2 b)⟩

/-- The common space embeds as a closed subspace whenever every set of ports is closed. -/
theorem isClosedEmbedding_spine (hP : ∀ s ⊆ P, IsClosed s) :
    IsClosedEmbedding (spine : Z → W) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_spine
  · exact fun _ _ h ↦ spine.inj h
  · intro s hs
    apply isClosed_iff.mpr
    constructor
    · simpa only [preimage_image_eq _ (fun _ _ h ↦ spine.inj h)] using hs
    · intro b
      apply hP
      intro y hy
      by_contra hn
      obtain ⟨z, _, hz⟩ := hy
      rw [copy_nonport b (⟨y, hn⟩ : ↥Pᶜ)] at hz
      cases hz

/-- The nonport points in one copy form an open set. -/
theorem isOpen_range_bulk (hP : IsClosed P) (b : B) :
    IsOpen (range (bulk (attach := attach) b)) := by
  classical
  apply isOpen_iff.mpr
  constructor
  · convert isOpen_empty (X := Z) using 1
    ext z
    simp
  · intro d
    by_cases h : d = b
    · subst d
      convert hP.isOpen_compl using 1
      ext y
      by_cases hy : y ∈ P <;> simp [copy, hy]
    · convert isOpen_empty (X := Y) using 1
      ext y
      by_cases hy : y ∈ P <;> simp [copy, hy, Ne.symm h]

/-- Attaching along a closed discrete subset preserves the closedness of singletons. -/
theorem t1Space [T1Space Z] [T1Space Y] (hP : ∀ s ⊆ P, IsClosed s) : T1Space W where
  t1 x := by
    classical
    cases x with
    | spine z =>
      simpa only [image_singleton] using
        (isClosedEmbedding_spine (attach := attach) hP).isClosedMap {z} isClosed_singleton
    | bulk b y =>
      apply isClosed_iff.mpr
      constructor
      · convert isClosed_empty (X := Z) using 1
        ext z
        simp
      · intro d
        by_cases he : d = b
        · subst d
          convert isClosed_singleton (x := y.val) using 1
          ext t
          by_cases ht : t ∈ P
          · have hn : t ≠ y.val := fun h ↦ y.property (h ▸ ht)
            simp [copy, ht, hn]
          · simp [copy, ht, Subtype.ext_iff]
        · convert isClosed_empty (X := Y) using 1
          ext t
          by_cases ht : t ∈ P <;> simp [copy, ht, he]

end PortAdjunction

end TopologyByExample
