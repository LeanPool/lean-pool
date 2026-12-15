/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Separation.GDelta
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Perfect

/-!
# Uncountable sections of dense G-delta subsets of products

A dense G-delta subset of a product of Baire spaces has dense vertical
sections for a dense set of first coordinates, when the second factor has
a countable base. If the second factor is nonempty, T1, and has no isolated
points, each such section is uncountable.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.BaireSections

variable {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An open dense subset of a product meets every nonempty open vertical window
over a dense open set of horizontal coordinates. -/
theorem open_dense_projection_window {U : Set (X × Y)} (hUo : IsOpen U)
    (hUd : Dense U) {V : Set Y} (hVo : IsOpen V) (hVn : V.Nonempty) :
    IsOpen (Prod.fst '' (U ∩ Prod.snd ⁻¹' V)) ∧
      Dense (Prod.fst '' (U ∩ Prod.snd ⁻¹' V)) := by
  refine ⟨isOpenMap_fst _ (hUo.inter (hVo.preimage continuous_snd)), ?_⟩
  apply dense_iff_inter_open.mpr
  intro W hWo hWn
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ :=
    hUd.inter_open_nonempty (W ×ˢ V) (hWo.prod hVo) (hWn.prod hVn)
  exact ⟨x, hx, (x, y), ⟨hxy, hy⟩, rfl⟩

/-- Dense G-delta sets have dense vertical sections over a dense set of points
in a Baire first factor, if the Baire second factor has a countable base. -/
theorem dense_setOf_dense_section [BaireSpace X] [BaireSpace Y]
    [SecondCountableTopology Y] {S : Set (X × Y)} (hSg : IsGδ S) (hSd : Dense S) :
    Dense {x : X | Dense ((fun y : Y ↦ (x, y)) ⁻¹' S)} := by
  obtain ⟨U, hUo, hSU⟩ := hSg.eq_iInter_nat
  have hUd (n : ℕ) : Dense (U n) := hSd.mono (by
    rw [hSU]
    exact iInter_subset U n)
  let A (i : ℕ × countableBasis Y) : Set X :=
    Prod.fst '' (U i.1 ∩ Prod.snd ⁻¹' (i.2 : Set Y))
  have hA (i : ℕ × countableBasis Y) : IsOpen (A i) ∧ Dense (A i) :=
    open_dense_projection_window (hUo i.1) (hUd i.1)
      (isOpen_of_mem_countableBasis i.2.property)
      (nonempty_of_mem_countableBasis i.2.property)
  apply (dense_iInter_of_isOpen (fun i ↦ (hA i).1) (fun i ↦ (hA i).2)).mono
  intro x hx
  have hd (n : ℕ) : Dense ((fun y : Y ↦ (x, y)) ⁻¹' U n) := by
    apply (isBasis_countableBasis Y).dense_iff.mpr
    intro V hV _
    obtain ⟨⟨z, y⟩, ⟨hu, hy⟩, he⟩ := mem_iInter.mp hx (n, ⟨V, hV⟩)
    change z = x at he
    subst z
    exact ⟨y, hy, hu⟩
  change Dense ((fun y : Y ↦ (x, y)) ⁻¹' S)
  rw [hSU, preimage_iInter]
  exact dense_iInter_of_isOpen
    (fun n ↦ (hUo n).preimage (continuous_const.prodMk continuous_id)) hd

/-- In a nonempty Baire T1 space without isolated points, a dense G-delta set
cannot be countable. -/
theorem not_countable_of_dense_isGδ [BaireSpace Y] [T1Space Y]
    [PerfectSpace Y] [Nonempty Y] {S : Set Y} (hSg : IsGδ S) (hSd : Dense S) :
    ¬S.Countable := by
  intro hSc
  have : Countable S := hSc.to_subtype
  have he : Sᶜ = ⋂ s : S, ({(s : Y)}ᶜ : Set Y) := by
    ext y
    simp only [mem_compl_iff, mem_iInter, mem_singleton_iff, Subtype.forall]
    constructor
    · intro hy i hi h
      exact hy (h.symm ▸ hi)
    · intro hy h
      exact hy y h rfl
  have hcd : Dense Sᶜ := by
    rw [he]
    exact dense_iInter_of_isOpen (fun _ ↦ isOpen_compl_singleton)
      (fun s ↦ dense_compl_singleton (s : Y))
  obtain ⟨y, hy, hny⟩ := (hSd.inter_of_Gδ hSg hSc.isGδ_compl hcd).nonempty
  exact hny hy

/-- A dense G-delta subset of this product has an uncountable vertical section. -/
theorem exists_uncountable_section [BaireSpace X] [Nonempty X] [BaireSpace Y]
    [SecondCountableTopology Y] [T1Space Y] [PerfectSpace Y] [Nonempty Y]
    {S : Set (X × Y)} (hSg : IsGδ S) (hSd : Dense S) :
    ∃ x : X, ¬((fun y : Y ↦ (x, y)) ⁻¹' S).Countable := by
  obtain ⟨x, hx⟩ := (dense_setOf_dense_section hSg hSd).nonempty
  exact ⟨x, not_countable_of_dense_isGδ
    (hSg.preimage (continuous_const.prodMk continuous_id)) hx⟩

end TopologyByExample.BaireSections
