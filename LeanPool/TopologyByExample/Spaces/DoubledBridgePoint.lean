/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Separation.Connected
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Theorems.CompactBiconnectedObstructions

/-!
# The ultrafilter bridge tree with its base point doubled

Two copies of the bridge tree over a point are identified everywhere except at their base
points. The resulting space is paracompact, biconnected, and has no dispersion point.
Its two base points are closed and cannot be separated by disjoint open sets.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology
open TopologyByExample.UltrafilterCorkscrew

namespace TopologyByExample

/-- The bridge tree over a point, with a second copy of the base point. -/
inductive DoubledBridgePoint where
  /-- A point in the original tree. -/
  | original (x : BridgeProfiles.Point)
  /-- The extra base point. -/
  | extra

namespace DoubledBridgePoint

private abbrev B := BridgeProfiles.Point

private abbrev root : B := .base ()

/-- The embedding of the second copy, using the extra point above the root. -/
def other (x : BridgeProfiles.Point) : DoubledBridgePoint := by
  classical
  exact if x = .base () then extra else original x

/-- The projection identifying the two base points. -/
def fold : DoubledBridgePoint → BridgeProfiles.Point
  | original x => x
  | extra => .base ()

private theorem fold_other (x : B) : fold (other x) = x := by
  by_cases hx : x = .base () <;> simp [other, fold, hx]

private theorem injective_other : Function.Injective other :=
  (show Function.LeftInverse fold other from fold_other).injective

private theorem fold_surjective : Function.Surjective fold := fun x ↦ ⟨original x, rfl⟩

/-- A set is open when its traces on the two copies of the bridge tree are open. -/
instance : TopologicalSpace DoubledBridgePoint where
  IsOpen U := IsOpen (original ⁻¹' U) ∧ IsOpen (other ⁻¹' U)
  isOpen_univ := ⟨isOpen_univ, isOpen_univ⟩
  isOpen_inter _ _ hs ht := ⟨hs.1.inter ht.1, hs.2.inter ht.2⟩
  isOpen_sUnion S hS := by
    constructor <;> rw [preimage_sUnion]
    · exact isOpen_biUnion fun U hU ↦ (hS U hU).1
    · exact isOpen_biUnion fun U hU ↦ (hS U hU).2

private theorem continuous_original : Continuous original := ⟨fun _ h ↦ h.1⟩

private theorem continuous_other : Continuous other := ⟨fun _ h ↦ h.2⟩

/-- Folding the two copies onto the original tree is continuous. -/
theorem continuous_fold : Continuous fold := by
  refine ⟨fun U hU ↦ ⟨hU, ?_⟩⟩
  simpa only [← preimage_comp, Function.comp_def, fold_other, preimage_id'] using hU

instance : Nonempty DoubledBridgePoint := ⟨extra⟩

instance : Nontrivial DoubledBridgePoint := ⟨⟨extra, original root, nofun⟩⟩

attribute [local instance] BridgeProfiles.Point.t2Space BridgeProfiles.Point.biconnectedSpace
  BridgeProfiles.Point.paracompactSpace

/-- Each singleton has a closed trace of at most one point on each sheet. -/
instance t1Space : T1Space DoubledBridgePoint where
  t1 x := by
    rw [← isOpen_compl_iff]
    have ho : Function.Injective original := fun _ _ h ↦ original.inj h
    exact ⟨((subsingleton_singleton.preimage ho).finite.isClosed).isOpen_compl,
      ((subsingleton_singleton.preimage injective_other).finite.isClosed).isOpen_compl⟩

/-- The two lifts of the base point cannot be separated by disjoint neighbourhoods. -/
theorem not_t2Space : ¬T2Space DoubledBridgePoint := by
  intro ht
  have he : {x : B | original x = other x} = ({root} : Set B)ᶜ := by
    ext x
    by_cases h : x = root <;> simp [other, h]
  have hclosed := isClosed_eq continuous_original continuous_other
  rw [he, isClosed_compl_iff] at hclosed
  have hall := (show IsClopen ({root} : Set B) from ⟨isClosed_singleton, hclosed⟩).eq_univ
    (singleton_nonempty _)
  exact (show (BiconnectedBridgeTree.apex 0 : B) ≠ root from nofun)
    (show (.apex 0 : B) ∈ ({root} : Set B) by rw [hall]; trivial)

private theorem range_union : range original ∪ range other = univ := by
  apply eq_univ_of_forall
  rintro (x | _)
  · exact Or.inl (mem_range_self x)
  · exact Or.inr ⟨root, by simp [other]⟩

private instance : PreconnectedSpace DoubledBridgePoint where
  isPreconnected_univ := by
    rw [← range_union]
    exact IsPreconnected.union (original (.apex 0)) (mem_range_self _)
      ⟨.apex 0, by simp [other]⟩
      (isPreconnected_range continuous_original) (isPreconnected_range continuous_other)

/-- Any nondegenerate connected subset meets an ultrafilter-large set of the common apexes. -/
private theorem trace_mem {S : Set DoubledBridgePoint} (hS : IsPreconnected S)
    (hn : ¬S.Subsingleton) : {n : ℕ | original (.apex n) ∈ S} ∈ freeU := by
  have himg := hS.image fold continuous_fold.continuousOn
  have hns : ¬(fold '' S).Subsingleton := by
    intro h
    have hnt := Set.not_subsingleton_iff.mp hn
    obtain ⟨x, hx⟩ := hnt.nonempty
    have hsub : S ⊆ {extra, original (fold x)} := by
      rintro (y | _) hy
      · exact Or.inr (congrArg original (h (mem_image_of_mem fold hy) (mem_image_of_mem fold hx)))
      · exact Or.inl rfl
    exact hS.infinite_of_nontrivial hnt (((finite_singleton _).insert _).subset hsub)
  apply (freeU.mem_or_compl_mem _).resolve_right
  intro hc
  apply hns
  apply BiconnectedBridgeTree.isTotallyDisconnected_compl_apex hc _ _ himg
  rintro _ ⟨x, hx, rfl⟩ ⟨n, hn', he⟩
  cases x with
  | original y =>
    change (.apex n : B) = y at he
    subst y
    exact hn' hx
  | extra => cases he

/-- Two nondegenerate connected sets share an apex. -/
instance biconnectedSpace : BiconnectedSpace DoubledBridgePoint where
  partition_subsingleton s t hs ht hd _ := by
    by_contra! hn
    obtain ⟨n, hns, hnt⟩ := freeU.nonempty_of_mem <|
      freeU.inter_mem (trace_mem hs hn.1.not_subsingleton) (trace_mem ht hn.2.not_subsingleton)
    exact disjoint_left.mp hd hns hnt

/-- A dispersion point upstairs would give a dispersion point downstairs. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint DoubledBridgePoint := by
  intro h
  obtain ⟨p, hp⟩ := h.exists_point
  apply BridgeProfiles.Point.not_hasDispersionPoint
  refine ⟨⟨fold p, fun s hs hc ↦ ?_⟩⟩
  have havoid : original '' s ⊆ {p}ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ he
    exact hs hx (congrArg fold (show original x = p from he))
  exact fun x hx y hy ↦ original.inj <|
    hp _ havoid (hc.image _ continuous_original.continuousOn)
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

/-- A nonconstant continuous real function on the original tree lifts along the projection. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace DoubledBridgePoint := fun _ ↦
  BridgeProfiles.Point.not_stronglyConnectedSpace
    (stronglyConnectedSpace_of_surjective fold_surjective continuous_fold)

/-- The projection maps onto a nontrivial Hausdorff biconnected space, which cannot be compact. -/
theorem not_compactSpace : ¬CompactSpace DoubledBridgePoint := by
  intro _
  have : CompactSpace B := fold_surjective.compactSpace continuous_fold
  exact BiconnectedBridgeTree.not_subsingleton (B := Unit)
    subsingleton_of_compactSpace_of_t2Space_of_biconnectedSpace

/-- Refine simultaneously on both sheets, then split each lifted refinement member in two. -/
instance paracompactSpace : ParacompactSpace DoubledBridgePoint where
  locallyFinite_refinement α U hU hcov := by
    classical
    choose i hi using iUnion_eq_univ_iff.mp hcov
    let V (x : B) := (original ⁻¹' U (i (original x))) ∩ (other ⁻¹' U (i (other x)))
    have hV x : IsOpen (V x) :=
      ((hU _).preimage continuous_original).inter ((hU _).preimage continuous_other)
    have hcovV : ⋃ x, V x = univ :=
      iUnion_eq_univ_iff.mpr fun x ↦ ⟨x, hi (original x), hi (other x)⟩
    obtain ⟨W, hWo, hWcov, hWlf, hWV⟩ := precise_refinement V hV hcovV
    let A (x : B) := (fold ⁻¹' W x) ∩ U (i (original x))
    let D (x : B) := (fold ⁻¹' W x) ∩ U (i (other x))
    have hlf := hWlf.preimage_continuous continuous_fold
    refine ⟨B ⊕ B, Sum.elim A D, ?_, ?_, ?_, ?_⟩
    · rintro (x | x) <;> exact ((hWo x).preimage continuous_fold).inter (hU _)
    · apply iUnion_eq_univ_iff.mpr
      intro z
      obtain ⟨x, hx⟩ := iUnion_eq_univ_iff.mp hWcov (fold z)
      have hv := hWV x hx
      cases z with
      | original y => exact ⟨.inl x, hx, hv.1⟩
      | extra =>
        refine ⟨.inr x, hx, ?_⟩
        simpa [other, fold] using hv.2
    · exact (hlf.subset (fun _ ↦ inter_subset_left (t := U _))).sumElim
        (hlf.subset (fun _ ↦ inter_subset_left (t := U _)))
    · rintro (x | x) <;> exact ⟨_, inter_subset_right⟩

end DoubledBridgePoint

end TopologyByExample
