/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DiscreteFamilies
public import LeanPool.TopologyByExample.Theorems.FullNormality

/-!
# Collectionwise normality and point-star refinements

Collectionwise normality expands discrete closed families into disjoint open
families. The class uses a set of subsets to avoid fixing an index universe;
the main expansion theorem accepts an arbitrary indexed family. Open point-star
refinements give these expansions without additional separation hypotheses.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology

namespace TopologyByExample

/-- Every discrete closed family admits pairwise disjoint open expansions. -/
class CollectionwiseNormalSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Expand a family represented by its distinct subsets. -/
  expand : ∀ S : Set (Set X), (∀ s ∈ S, IsClosed s) →
    IsDiscreteFamily (fun s : S ↦ s.val) →
    ∃ U : S → Set X, (∀ s, IsOpen (U s)) ∧ (∀ s, s.val ⊆ U s) ∧
      Pairwise (fun s t ↦ Disjoint (U s) (U t))

variable {X : Type*} [TopologicalSpace X]

/-- Reindexing a discrete family by its distinct sets preserves discreteness. -/
theorem IsDiscreteFamily.on_range {ι : Type*} {H : ι → Set X} (hH : IsDiscreteFamily H) :
    IsDiscreteFamily (fun s : range H ↦ s.val) := by
  intro x
  obtain ⟨U, hUo, hxU, hU⟩ := hH x
  refine ⟨U, hUo, hxU, ?_⟩
  intro s t hs ht
  obtain ⟨i, hi⟩ := s.property
  obtain ⟨j, hj⟩ := t.property
  have he := hU i j (hi ▸ hs) (hj ▸ ht)
  apply Subtype.ext
  rw [← hi, ← hj, he]

/-- Collectionwise normality expands discrete closed families in any index universe. -/
theorem CollectionwiseNormalSpace.disjoint_open_expansion [CollectionwiseNormalSpace X]
    {ι : Type*} (H : ι → Set X) (hHc : ∀ i, IsClosed (H i)) (hH : IsDiscreteFamily H) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, H i ⊆ U i) ∧
      Pairwise (fun i j ↦ Disjoint (U i) (U j)) := by
  classical
  obtain ⟨V, hVo, hHV, hVV⟩ := CollectionwiseNormalSpace.expand (range H)
    (fun s ⟨i, hi⟩ ↦ hi ▸ hHc i) hH.on_range
  let U (i : ι) : Set X := if (H i).Nonempty then V ⟨H i, mem_range_self i⟩ else ∅
  refine ⟨U, ?_, ?_, ?_⟩
  · intro i
    dsimp [U]
    split_ifs
    · exact hVo _
    · exact isOpen_empty
  · intro i x hx
    exact (show U i = V ⟨H i, mem_range_self i⟩ from ite_eq_left ⟨x, hx⟩) ▸ hHV _ hx
  · intro i j hij
    dsimp [U]
    split_ifs with hi hj
    · apply hVV
      intro he
      have he' : H i = H j := congrArg Subtype.val he
      obtain ⟨x, hx⟩ := hi
      exact disjoint_left.1 (hH.pairwiseDisjoint hij) hx (he' ▸ hx)
    all_goals simp

/-- Point-star refinements expand every discrete family, even without closedness. -/
theorem FullyT4Space.disjoint_open_expansion [FullyT4Space X]
    {ι : Type*} (H : ι → Set X) (hH : IsDiscreteFamily H) :
    ∃ W : ι → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, H i ⊆ W i) ∧
      Pairwise (fun i j ↦ Disjoint (W i) (W j)) := by
  classical
  choose U hUo hxU hU using hH
  have hcover : ⋃₀ range U = univ := by
    rw [sUnion_range, iUnion_eq_univ_iff]
    exact fun x ↦ ⟨x, hxU x⟩
  obtain ⟨V, hVo, hV, hstar⟩ := FullyT4Space.pointStar_refinement (range U)
    (forall_mem_range.2 hUo) hcover
  let W (i : ι) := ⋃₀ {v ∈ V | (v ∩ H i).Nonempty}
  refine ⟨W, fun i ↦ isOpen_sUnion fun v hv ↦ hVo v hv.1, ?_, ?_⟩
  · intro i x hxi
    obtain ⟨v, hv, hxv⟩ := mem_sUnion.1 (hV ▸ mem_univ x)
    exact mem_sUnion.2 ⟨v, ⟨hv, x, hxv, hxi⟩, hxv⟩
  · intro i j hij
    apply disjoint_left.2
    intro x hxi hxj
    obtain ⟨v, ⟨hv, a, hav, hai⟩, hxv⟩ := mem_sUnion.1 hxi
    obtain ⟨w, ⟨hw, b, hbw, hbj⟩, hxw⟩ := mem_sUnion.1 hxj
    obtain ⟨_, ⟨y, rfl⟩, hsub⟩ := hstar x
    exact hij (hU y i j ⟨a, hsub v hv hxv hav, hai⟩ ⟨b, hsub w hw hxw hbw, hbj⟩)

instance (priority := 100) FullyT4Space.collectionwiseNormalSpace [FullyT4Space X] :
    CollectionwiseNormalSpace X where
  expand S _ hS := FullyT4Space.disjoint_open_expansion (fun s : S ↦ s.val) hS

instance (priority := 100) CollectionwiseNormalSpace.normalSpace [CollectionwiseNormalSpace X] :
    NormalSpace X where
  normal A B hA hB hAB := by
    let H : Bool → Set X := fun i ↦ if i then B else A
    have hpair : Pairwise (fun i j ↦ Disjoint (H i) (H j)) := by
      intro i j hij
      cases i <;> cases j
      · exact False.elim (hij rfl)
      · exact hAB
      · exact hAB.symm
      · exact False.elim (hij rfl)
    have hclosed : ∀ J : Set Bool, IsClosed (⋃ i ∈ J, H i) := by
      intro J
      have h : IsClosed (⋃ i : J, H i.val) := isClosed_iUnion_of_finite (fun i ↦ by
        cases i.val <;> assumption)
      simpa only [iUnion_subtype] using h
    have hdisc := isDiscreteFamily_of_pairwiseDisjoint_of_isClosed_biUnion hpair hclosed
    obtain ⟨U, hUo, hHU, hUU⟩ := CollectionwiseNormalSpace.disjoint_open_expansion H
      (fun i ↦ by cases i <;> assumption) hdisc
    exact ⟨U false, U true, hUo false, hUo true, hHU false, hHU true, hUU (by decide)⟩

/-- Every paracompact Hausdorff space is collectionwise normal. -/
theorem collectionwiseNormalSpace_of_paracompactSpace [ParacompactSpace X] [T2Space X] :
    CollectionwiseNormalSpace X := by
  let := fullyT4Space_of_normalSpace_of_paracompactSpace (X := X)
  infer_instance

end TopologyByExample
