/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.StationaryGraphTail
public import LeanPool.TopologyByExample.Theorems.DiamondScatteredQuotient
public import LeanPool.TopologyByExample.Theorems.StationaryOrdinal

/-!
# Collapsed endpoint fibres of a stationary graph

Collapsing the zero fibre gives a totally separated scattered space without a clopen base.
Collapsing both endpoint fibres separately gives a scattered space that fails total
separation. Both quotients are normal, Hausdorff and countably metacompact.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace Function
namespace TopologyByExample.StationaryGraph
open Conj3ScatteredNormalZD


/-- Countable metacompactness passes to a quotient which is a homeomorphism off
finitely many exceptional image points, provided their preimage is closed. -/
private theorem cmc_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CountablyMetacompactSpace X] (q : X → Y) (hq : Continuous q) (hs : Surjective q)
    {E : Set Y} (hE : E.Finite)
    (hinj : InjOn q (q ⁻¹' E)ᶜ)
    (hop : ∀ U : Set X, IsOpen U → IsOpen (q '' (U \ q ⁻¹' E))) :
    CountablyMetacompactSpace Y := by
  classical
  refine ⟨fun U hUc hUo hc ↦ ?_⟩
  obtain ⟨C,hCU,hCf,hEC⟩ := hE.isCompact.elim_finite_subcover_image (c := id) hUo
    (by simpa only [id, ← sUnion_eq_biUnion, hc] using subset_univ E)
  have he : E ⊆ ⋃₀ C := by simpa only [id, ← sUnion_eq_biUnion] using hEC
  obtain ⟨V,hV,hcov,hpf,href⟩ := CountablyMetacompactSpace.pointFinite_refinement
    (preimage q '' U) (hUc.image _) (by
      rintro _ ⟨u,hu,rfl⟩
      exact (hUo u hu).preimage hq) (by
      apply eq_univ_of_forall
      intro x
      obtain ⟨u,hu,hxu⟩ := mem_sUnion.mp (hc ▸ mem_univ (q x))
      exact mem_sUnion.mpr ⟨q ⁻¹' u,mem_image_of_mem _ hu,hxu⟩)
  let g (v : Set X) := q '' (v \ q ⁻¹' E)
  refine ⟨C ∪ g '' V,?_,?_,?_,?_⟩
  · rintro _ (hw | ⟨v,hv,rfl⟩)
    · exact hUo _ (hCU hw)
    · exact hop v (hV v hv)
  · apply eq_univ_of_forall
    intro y
    by_cases hy : y ∈ E
    · obtain ⟨w,hw,hyw⟩ := mem_sUnion.mp (he hy)
      exact mem_sUnion.mpr ⟨w,Or.inl hw,hyw⟩
    · obtain ⟨x,rfl⟩ := hs y
      obtain ⟨v,hv,hx⟩ := mem_sUnion.mp (hcov ▸ mem_univ x)
      exact mem_sUnion.mpr ⟨g v,Or.inr (mem_image_of_mem g hv),x,⟨hx,hy⟩,rfl⟩
  · intro y
    obtain ⟨x,rfl⟩ := hs y
    apply Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    apply (hCf.union (((hpf x).image Subtype.val).image g)).subset
    rintro _ ⟨⟨w,hw⟩,hx,rfl⟩
    rcases hw with hw | ⟨v,hv,rfl⟩
    · exact Or.inl hw
    · obtain ⟨z,⟨hz,he⟩,hqz⟩ := hx
      have e : z = x := hinj he (fun hx ↦ he (show q z ∈ E from hqz ▸ hx)) hqz
      exact Or.inr ⟨v,⟨⟨v,hv⟩,e ▸ hz,rfl⟩,rfl⟩
  · rintro _ (hw | ⟨v,hv,rfl⟩)
    · exact ⟨_,hCU hw,subset_rfl⟩
    · obtain ⟨_,⟨u,hu,rfl⟩,hsub⟩ := href v hv
      exact ⟨u,hu,image_subset_iff.mpr (sdiff_subset.trans hsub)⟩

/-- The stationary graph on the successor of the successor of the continuum. -/
abbrev Base := Graph StationaryOrdinal.frame

/-- The fibre of the height projection at a specific colour. -/
def fibre (t : unitInterval) : Set Base := height StationaryOrdinal.frame ⁻¹' {t}

private theorem closed_fibre (t : unitInterval) : IsClosed (fibre t) :=
  isClosed_singleton.preimage continuous_height

private theorem inhabited_fibre (t : unitInterval) : (fibre t).Nonempty := by
  obtain ⟨x,_,h⟩ := exists_above_height (F := StationaryOrdinal.frame) t
    (Classical.arbitrary StationaryOrdinal.Index)
  exact ⟨x,h⟩

private theorem disj : Disjoint (fibre 0) (fibre 1) :=
  disjoint_left.2 fun x hx hy ↦ zero_ne_one
    ((show height _ x = 0 from hx).symm.trans (show height _ x = 1 from hy))

private theorem nosep : ¬ ∃ C : Set Base, IsClopen C ∧ fibre 0 ⊆ C ∧ Disjoint C (fibre 1) := by
  rintro ⟨C,hC,hz,ho⟩
  exact not_endpoint_separator hC (fun _ hx ↦ hz hx) (fun _ hx ↦ disjoint_right.1 ho hx)

/-- Collapse the zero fibre to one point. -/
abbrev SpaceTS := CollapseOne Base (fibre 0)

namespace SpaceTS

instance : Nontrivial SpaceTS := by
  obtain ⟨x,hx⟩ := inhabited_fibre 1
  exact ⟨⟨.pt,.of ⟨x,disjoint_right.1 disj hx⟩,by intro h; cases h⟩⟩

instance : T2Space SpaceTS := t2Space_collapseOne (closed_fibre 0) (inhabited_fibre 0)
instance : NormalSpace SpaceTS := normalSpace_collapseOne (closed_fibre 0) (inhabited_fibre 0)
instance : ScatteredSpace SpaceTS := scatteredSpace_collapseOne (closed_fibre 0)
instance : TotallySeparatedSpace SpaceTS := totallySeparatedSpace_collapseOne (closed_fibre 0)

theorem not_zeroDimensionalSpace : ¬ ZeroDimensionalSpace SpaceTS :=
  not_zeroDimensionalSpace_collapseOne (closed_fibre 1) disj nosep

instance : CountablyMetacompactSpace SpaceTS := by
  apply cmc_image (collapseOneMap (fibre 0)) (continuous_collapseOneMap _)
    (collapseOneMap_surjective (inhabited_fibre 0)) (finite_singleton CollapseOne.pt)
  · intro x hx y hy he
    have hx' : x ∉ fibre 0 := fun h ↦ hx (collapseOneMap_eq_pt_iff.mpr h)
    have e : collapseOneMap (fibre 0) x = .of ⟨x,hx'⟩ := collapseOneMap_eq_of_iff.mpr rfl
    exact (collapseOneMap_eq_of_iff.mp (he.symm.trans e)).symm
  · intro U hU
    rw [collapseOneMap_preimage_pt]
    exact isOpen_image_collapseOneMap_of_disjoint (hU.sdiff (closed_fibre 0)) disjoint_sdiff_left

end SpaceTS

/-- Collapse each of the two endpoint fibres to its own point. -/
abbrev SpaceNotTS := CollapseTwo Base (fibre 0) (fibre 1)

namespace SpaceNotTS

instance : Nontrivial SpaceNotTS := ⟨⟨.ptA,.ptB,by intro h; cases h⟩⟩
instance : T2Space SpaceNotTS :=
  t2Space_collapseTwo (closed_fibre 0) (closed_fibre 1) disj (inhabited_fibre 0) (inhabited_fibre 1)
instance : NormalSpace SpaceNotTS :=
  normalSpace_collapseTwo (closed_fibre 0) (closed_fibre 1) disj
    (inhabited_fibre 0) (inhabited_fibre 1)
instance : ScatteredSpace SpaceNotTS :=
  scatteredSpace_collapseTwo (closed_fibre 0) (closed_fibre 1) disj
    (inhabited_fibre 0) (inhabited_fibre 1)

theorem not_totallySeparatedSpace : ¬ TotallySeparatedSpace SpaceNotTS :=
  not_totallySeparatedSpace_collapseTwo disj nosep

theorem not_zeroDimensionalSpace : ¬ ZeroDimensionalSpace SpaceNotTS :=
  not_zeroDimensionalSpace_collapseTwo (closed_fibre 0) (closed_fibre 1) disj
    (inhabited_fibre 0) (inhabited_fibre 1) nosep

instance : CountablyMetacompactSpace SpaceNotTS := by
  let q := collapseTwoMap (fibre 0) (fibre 1)
  let E : Set SpaceNotTS := {.ptA,.ptB}
  have eh : q ⁻¹' E = fibre 0 ∪ fibre 1 := by
    ext x
    exact or_congr collapseTwoMap_eq_ptA_iff (collapseTwoMap_eq_ptB_iff disj)
  apply cmc_image q (continuous_collapseTwoMap _ _)
    (collapseTwoMap_surjective disj (inhabited_fibre 0) (inhabited_fibre 1))
    (E := E) ((finite_singleton _).insert _)
  · intro x hx y hy he
    have hx' : x ∉ fibre 0 ∪ fibre 1 := by simpa only [eh,mem_compl_iff] using hx
    have e : q x = .of ⟨x,fun h ↦ hx' (Or.inl h),fun h ↦ hx' (Or.inr h)⟩ :=
      collapseTwoMap_eq_of_iff.mpr rfl
    exact (collapseTwoMap_eq_of_iff.mp (he.symm.trans e)).symm
  · intro U hU
    rw [eh]
    apply isOpen_image_collapseTwoMap_of_saturated disj
      (hU.sdiff ((closed_fibre 0).union (closed_fibre 1)))
    · exact Or.inr (disjoint_sdiff_left.mono_right subset_union_left)
    · exact Or.inr (disjoint_sdiff_left.mono_right subset_union_right)

end SpaceNotTS
end TopologyByExample.StationaryGraph
