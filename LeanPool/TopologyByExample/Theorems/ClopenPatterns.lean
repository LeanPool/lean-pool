/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.GDelta.Basic

/-!
# Finite clopen patterns and their compact realizations

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Topology TopologicalSpace
namespace TopologyByExample.ClopenPatterns

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The clopen set specified by a signed coordinate. -/
def literal (A : ι → Clopens X) (i : ι × Bool) : Clopens X :=
  if i.2 then A i.1 else (A i.1)ᶜ

/-- A finite Boolean pattern of clopen coordinates. -/
def cell (A : ι → Clopens X) (s : Finset (ι × Bool)) : Set X :=
  ⋂ i ∈ s, (literal A i : Set X)

/-- Finite Boolean patterns are clopen. -/
theorem isClopen_cell (A : ι → Clopens X) (s : Finset (ι × Bool)) :
    IsClopen (cell A s) := isClopen_biInter_finset fun i _ ↦ (literal A i).isClopen

/-- The complete membership pattern of a point. -/
def signature (A : ι → Clopens X) (x : X) (i : ι) : Bool := by
  classical
  exact decide (x ∈ A i)

/-- A point satisfies a literal exactly when its signature has the indicated value. -/
theorem mem_literal_iff (A : ι → Clopens X) (x : X) (i : ι × Bool) :
    x ∈ (literal A i : Set X) ↔ signature A x i.1 = i.2 := by
  classical
  rcases i with ⟨i, b⟩
  cases b <;> simp [literal, signature, Clopens.coe_compl]

/-- Membership in a finite pattern in terms of coordinates. -/
theorem mem_cell_iff (A : ι → Clopens X) (s : Finset (ι × Bool)) (x : X) :
    x ∈ cell A s ↔ ∀ i ∈ s, signature A x i.1 = i.2 := by
  simp only [cell, mem_iInter, mem_literal_iff]

/-- Combining patterns intersects their realizations. -/
theorem cell_union [DecidableEq ι] (A : ι → Clopens X) (s t : Finset (ι × Bool)) :
    cell A (s ∪ t) = cell A s ∩ cell A t := by
  classical
  ext x
  simp only [mem_cell_iff, Finset.mem_union, or_imp, forall_and, mem_inter_iff]

/-- The fibre of a complete Boolean signature. -/
def fibre (A : ι → Clopens X) (t : ι → Bool) : Set X := {x | signature A x = t}

/-- A signature fibre is an intersection of clopen literals. -/
theorem fibre_eq_iInter (A : ι → Clopens X) (t : ι → Bool) :
    fibre A t = ⋂ i, (literal A (i, t i) : Set X) := by
  ext x
  simp only [fibre, mem_ofPred, mem_iInter, mem_literal_iff]
  exact funext_iff

/-- Countably many coordinates give G-delta fibres. -/
theorem isGδ_fibre [Countable ι] (A : ι → Clopens X) (t : ι → Bool) :
    IsGδ (fibre A t) := by
  rw [fibre_eq_iInter]
  exact IsGδ.iInter_of_isOpen fun i ↦ (literal A (i, t i)).isOpen

/-- Two clopen families realize exactly the same finite Boolean patterns. -/
def SamePatterns (A : ι → Clopens X) (B : ι → Clopens Y) : Prop :=
  ∀ s, (cell A s).Nonempty ↔ (cell B s).Nonempty

/-- Pattern equivalence is symmetric. -/
theorem SamePatterns.symm {A : ι → Clopens X} {B : ι → Clopens Y}
    (h : SamePatterns A B) : SamePatterns B A := fun s ↦ (h s).symm

/-- Compactness upgrades agreement on finite patterns to agreement on complete signatures. -/
theorem SamePatterns.exists_signature [CompactSpace Y]
    {A : ι → Clopens X} {B : ι → Clopens Y} (h : SamePatterns A B) (x : X) :
    ∃ y : Y, signature B y = signature A x := by
  classical
  have hn : (⋂ i, (literal B (i, signature A x i) : Set Y)).Nonempty := by
    apply CompactSpace.iInter_nonempty (fun i ↦ (literal B (i, signature A x i)).isClosed)
    intro s
    let f : ι → ι × Bool := fun i ↦ (i, signature A x i)
    have hx : x ∈ cell A (s.image f) := by
      rw [mem_cell_iff]
      rintro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      rfl
    obtain ⟨y, hy⟩ := (h (s.image f)).mp ⟨x, hx⟩
    refine ⟨y, mem_iInter₂.mpr fun i hi ↦ ?_⟩
    exact (mem_literal_iff B y _).mpr
      ((mem_cell_iff B _ y).mp hy (f i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
  rw [← fibre_eq_iInter] at hn
  exact hn

/-- Points in the same fibre satisfy the same finite patterns. -/
theorem mem_cell_of_signature_eq {A : ι → Clopens X} {B : ι → Clopens Y}
    {x : X} {y : Y} (h : signature A x = signature B y) (s : Finset (ι × Bool)) :
    x ∈ cell A s ↔ y ∈ cell B s := by
  simp only [mem_cell_iff, h]

/-- Reindexing a clopen family transports a finite pattern by its image. -/
theorem cell_reindex [DecidableEq ι] {κ : Type*} (A : ι → Clopens X) (f : κ → ι)
    (s : Finset (κ × Bool)) :
    cell (A ∘ f) s = cell A (s.image (fun i ↦ (f i.1, i.2))) := by
  classical
  ext x
  simp only [mem_cell_iff, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  rfl

/-- Agreement of finite patterns survives arbitrary reindexing. -/
theorem SamePatterns.reindex {κ : Type*} {A : ι → Clopens X} {B : ι → Clopens Y}
    (h : SamePatterns A B) (f : κ → ι) : SamePatterns (A ∘ f) (B ∘ f) := by
  classical
  intro s
  rw [cell_reindex, cell_reindex]
  exact h _

/-- Changing only unused coordinates does not change a finite pattern. -/
theorem cell_congr_on {A B : ι → Clopens X} (s : Finset (ι × Bool))
    (h : ∀ i ∈ s, A i.1 = B i.1) : cell A s = cell B s := by
  classical
  ext x
  simp only [mem_cell_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  exact Iff.of_eq (congrArg (fun C : Clopens X ↦ decide (x ∈ C) = i.2) (h i hi))

end TopologyByExample.ClopenPatterns
