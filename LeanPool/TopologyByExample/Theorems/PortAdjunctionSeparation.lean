/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DiscreteTraceExtensions
public import LeanPool.TopologyByExample.Theorems.PortAdjunction

/-!
# Separation and countable metacompactness of port adjunctions

Open sets in the common space and in the attached copies glue when their traces agree. Choosing
separations with prescribed traces transfers complete normality, and choosing open envelopes of
decreasing closed sets in the same way transfers countable metacompactness.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample.PortAdjunction

variable {B Z Y : Type*} {P : Set Y} {attach : B → P → Z}

local notation "W" => PortAdjunction B Z P attach

/-- The set with prescribed membership on the spine and away from the ports in each copy. -/
def glueSet (U : Set Z) (V : B → Set Y) : Set W :=
  {x | match x with
    | .spine z => z ∈ U
    | .bulk b y => y.val ∈ V b}

private def traceSet (b : B) (U : Set Z) : Set Y :=
  Subtype.val '' ((attach b) ⁻¹' U)

private theorem traceSet_mem (b : B) (p : P) (U : Set Z) :
    p.val ∈ traceSet (attach := attach) b U ↔ attach b p ∈ U := by
  simp [traceSet]

variable [TopologicalSpace Z] [TopologicalSpace Y]

/-- Compatible open sets assemble to an open set of the adjunction. -/
theorem isOpen_glueSet {U : Set Z} {V : B → Set Y} (hU : IsOpen U) (hV : ∀ b, IsOpen (V b))
    (h : ∀ b (p : P), p.val ∈ V b ↔ attach b p ∈ U) :
    IsOpen (glueSet (attach := attach) U V) := by
  refine isOpen_iff.mpr ⟨hU, fun b ↦ ?_⟩
  convert hV b using 1
  ext y
  by_cases hy : y ∈ P
  · rw [mem_preimage, copy_port b (⟨y, hy⟩ : P)]
    exact (h b ⟨y, hy⟩).symm
  · rw [mem_preimage, copy_nonport b (⟨y, hy⟩ : ↥Pᶜ)]
    rfl

omit [TopologicalSpace Z] [TopologicalSpace Y] in
private theorem subset_glueSet {A : Set W} {U : Set Z} {V : B → Set Y}
    (hU : spine ⁻¹' A ⊆ U) (hV : ∀ b, copy b ⁻¹' A ⊆ V b) : A ⊆ glueSet U V := by
  rintro (z | ⟨b, y⟩) hx
  · exact hU hx
  · exact hV b (by simpa using hx : copy b y.val ∈ A)

private theorem glued_separation [CompletelyNormalSpace Y]
    (hP : ∀ s ⊆ P, IsClosed s) {E F : Set W} (hEF : Disjoint (closure E) F)
    (hFE : Disjoint E (closure F)) (hZ : SeparatedNhds (spine ⁻¹' E) (spine ⁻¹' F)) :
    SeparatedNhds E F := by
  obtain ⟨U, V, hU, hV, hEU, hFV, hUV⟩ := hZ
  let S := U \ (spine ⁻¹' closure F)
  let T := V \ (spine ⁻¹' closure E)
  have hES : spine ⁻¹' E ⊆ S := fun _ hx ↦ ⟨hEU hx, disjoint_left.mp hFE hx⟩
  have hFT : spine ⁻¹' F ⊆ T := fun _ hx ↦ ⟨hFV hx, disjoint_right.mp hEF hx⟩
  have hST : Disjoint S T := hUV.mono sdiff_subset sdiff_subset
  have hp (b : B) : ∃ G H : Set Y, IsOpen G ∧ IsOpen H ∧ copy b ⁻¹' E ⊆ G ∧
      copy b ⁻¹' F ⊆ H ∧ Disjoint G H ∧
      (∀ p : P, p.val ∈ G ↔ attach b p ∈ S) ∧ (∀ p : P, p.val ∈ H ↔ attach b p ∈ T) := by
    have hc := continuous_copy (attach := attach) b
    obtain ⟨G, H, hG, hH, hEG, hFH, hGH, hg, hh⟩ := exists_open_separation_with_traces hP
      ((hEF.preimage (copy b)).mono_left (hc.closure_preimage_subset E))
      ((hFE.preimage (copy b)).mono_right (hc.closure_preimage_subset F))
      (S := traceSet (attach := attach) b S) (T := traceSet (attach := attach) b T)
      (fun _ ⟨p, _, he⟩ ↦ he ▸ p.property)
      (fun _ ⟨p, _, he⟩ ↦ he ▸ p.property)
      (fun y ⟨hy, hp⟩ ↦ (traceSet_mem (attach := attach) b ⟨y, hp⟩ S).mpr <| hES <| by
        simpa only [mem_preimage, copy_port b (⟨y, hp⟩ : P)] using hy)
      (fun y ⟨hy, hp⟩ ↦ (traceSet_mem (attach := attach) b ⟨y, hp⟩ T).mpr <| hFT <| by
        simpa only [mem_preimage, copy_port b (⟨y, hp⟩ : P)] using hy)
      (disjoint_left.mpr fun _ ⟨p, hp, he⟩ ht ↦ disjoint_left.mp hST hp
        ((traceSet_mem (attach := attach) b p T).mp (he ▸ ht)))
      (disjoint_left.mpr fun _ ⟨p, hp, he⟩ hf ↦ hp.2 <| by
        have hx := hc.closure_preimage_subset F (he ▸ hf)
        simpa only [mem_preimage, copy_port] using hx)
      (disjoint_right.mpr fun _ ⟨p, hp, he⟩ he' ↦ hp.2 <| by
        have hx := hc.closure_preimage_subset E (he ▸ he')
        simpa only [mem_preimage, copy_port] using hx)
    exact ⟨G, H, hG, hH, hEG, hFH, hGH,
      fun p ↦ (hg p p.property).trans (traceSet_mem (attach := attach) b p S),
      fun p ↦ (hh p p.property).trans (traceSet_mem (attach := attach) b p T)⟩
  choose G H hG hH hEG hFH hGH hg hh using hp
  refine ⟨glueSet S G, glueSet T H,
    isOpen_glueSet (hU.sdiff (isClosed_closure.preimage continuous_spine)) hG hg,
    isOpen_glueSet (hV.sdiff (isClosed_closure.preimage continuous_spine)) hH hh,
    subset_glueSet hES hEG, subset_glueSet hFT hFH, disjoint_left.mpr ?_⟩
  rintro (z | ⟨b, y⟩)
  · exact fun hs ht ↦ disjoint_left.mp hST hs ht
  · exact fun hs ht ↦ disjoint_left.mp (hGH b) hs ht

/-- A normal spine with completely normal copies yields a normal adjunction. -/
theorem normalSpace [NormalSpace Z] [CompletelyNormalSpace Y]
    (hP : ∀ s ⊆ P, IsClosed s) : NormalSpace W where
  normal E F hE hF hd := glued_separation hP (by rwa [hE.closure_eq]) (by rwa [hF.closure_eq])
    (normal_separation (hE.preimage continuous_spine) (hF.preimage continuous_spine)
      (hd.preimage spine))

/-- Complete normality is preserved by attaching along a closed discrete subspace. -/
theorem completelyNormalSpace [CompletelyNormalSpace Z] [CompletelyNormalSpace Y]
    (hP : ∀ s ⊆ P, IsClosed s) : CompletelyNormalSpace W where
  completely_normal E F hEF hFE := separatedNhds_iff_disjoint.mp <| glued_separation hP hEF hFE <|
    separatedNhds_iff_disjoint.mpr (completely_normal
      ((hEF.preimage spine).mono_left (continuous_spine.closure_preimage_subset E))
      ((hFE.preimage spine).mono_right (continuous_spine.closure_preimage_subset F)))

/-- Countable metacompactness is preserved by attaching along a closed discrete subspace. -/
theorem countablyMetacompactSpace [CountablyMetacompactSpace Z] [CountablyMetacompactSpace Y]
    (hP : ∀ s ⊆ P, IsClosed s) : CountablyMetacompactSpace W := by
  apply countablyMetacompactSpace_of_open_envelopes
  intro F hF hm hi
  obtain ⟨S, hS, hFS, hSm, hSi⟩ := exists_antitone_open_envelopes (fun n ↦ spine ⁻¹' F n)
    (fun n ↦ (hF n).preimage continuous_spine) (fun _ _ h ↦ preimage_mono (hm h))
    (by rw [← preimage_iInter, hi, preimage_empty])
  have hp (b : B) := exists_open_envelopes_with_traces hP (fun n ↦ copy b ⁻¹' F n)
    (fun n ↦ traceSet (attach := attach) b (S n)) (fun n ↦ (hF n).preimage (continuous_copy b))
    (fun _ _ h ↦ preimage_mono (hm h)) (by rw [← preimage_iInter, hi, preimage_empty])
    (fun n _ ⟨p, _, he⟩ ↦ he ▸ p.property) (fun n y ⟨hy, hp⟩ ↦
      (traceSet_mem (attach := attach) b ⟨y, hp⟩ (S n)).mpr <| hFS n <| by
        simpa only [mem_preimage, copy_port b (⟨y, hp⟩ : P)] using hy)
    (fun _ _ h ↦ image_mono (preimage_mono (hSm h))) (by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨p, _, he⟩ := mem_iInter.mp hy 0
      have hs : attach b p ∈ ⋂ n, S n := mem_iInter.mpr fun n ↦
        (traceSet_mem (attach := attach) b p _).mp (he ▸ mem_iInter.mp hy n)
      simp [hSi] at hs)
  choose V hV hFV hiV hVS using hp
  refine ⟨fun n ↦ glueSet (S n) (fun b ↦ V b n), fun n ↦ isOpen_glueSet (hS n) (hV · n)
    (fun b p ↦ (hVS b n p p.property).trans (traceSet_mem (attach := attach) b p (S n))),
    fun n ↦ subset_glueSet (hFS n) (hFV · n), eq_empty_of_forall_notMem ?_⟩
  rintro (z | ⟨b, y⟩) hx
  · have h : z ∈ ⋂ n, S n := mem_iInter.mpr fun n ↦ mem_iInter.mp hx n
    simp [hSi] at h
  · have h : y.val ∈ ⋂ n, V b n := mem_iInter.mpr fun n ↦ mem_iInter.mp hx n
    simp [hiV b] at h

end TopologyByExample.PortAdjunction
