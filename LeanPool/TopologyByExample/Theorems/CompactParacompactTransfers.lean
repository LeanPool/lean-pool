/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Operators.CountablePower
public import LeanPool.TopologyByExample.Operators.PointBlowUp
public import LeanPool.TopologyByExample.Operators.ProductTransfers
public import LeanPool.TopologyByExample.Operators.Wedge
public import LeanPool.TopologyByExample.Theorems.Dowker
public import LeanPool.TopologyByExample.Theorems.DowkerCompactProduct
public import LeanPool.TopologyByExample.Theorems.Paracompactness
public import LeanPool.TopologyByExample.Theorems.PathlessConeTransfers
public import LeanPool.TopologyByExample.Theorems.PerfectSecondCountableProduct
public import LeanPool.TopologyByExample.Theorems.UniformConeMetacompact
public import LeanPool.TopologyByExample.Theorems.UniformConeTransfers

/-!
# Compactness, paracompactness, and perfect normality operator transfers

This file establishes compactness and paracompactness transfers for closed-point wedge sums,
indiscrete tail and loop blow-ups, pathless cones, uniform-height cones, products, and countable
powers, together with unconditional normality (for normal countably paracompact bases) and
perfect normality transfers for the uniform-height cone.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function

universe u v

/-! ### Compactness and paracompactness along surjective inducing maps -/

namespace Topology.IsInducing

variable {X' : Type u} {X : Type v} [TopologicalSpace X'] [TopologicalSpace X] {f : X' → X}

/-- Along a surjective inducing map, the domain is compact if and only if the codomain is. -/
theorem compactSpace_iff_of_surjective (hf : IsInducing f) (hs : Surjective f) :
    CompactSpace X' ↔ CompactSpace X := by
  rw [← isCompact_univ_iff, ← isCompact_univ_iff, hf.isCompact_iff, image_univ_of_surjective hs]

/-- Along a surjective inducing map, the domain is paracompact if and only if the codomain is. -/
theorem paracompactSpace_iff_of_surjective (hf : IsInducing f) (hs : Surjective f) :
    ParacompactSpace X' ↔ ParacompactSpace X := by
  have ho := hf.isOpenMap_of_surjective hs
  rw [TopologyByExample.paracompactSpace_iff_sets, TopologyByExample.paracompactSpace_iff_sets]
  refine ⟨fun h U hUo hU ↦ ?_, fun h U' hU'o hU' ↦ ?_⟩
  · obtain ⟨V, hVo, hV, hVf, hVU⟩ := h (preimage f '' U)
      (forall_mem_image.2 fun u hu ↦ (hUo u hu).preimage hf.continuous)
      (by rw [sUnion_image, ← preimage_iUnion₂, ← sUnion_eq_biUnion, hU, preimage_univ])
    refine ⟨image f '' V, forall_mem_image.2 fun v hv ↦ ho _ (hVo v hv), ?_, ?_, ?_⟩
    · refine eq_univ_of_forall fun x ↦ ?_
      obtain ⟨x', rfl⟩ := hs x
      obtain ⟨v, hv, hx'⟩ := mem_sUnion.1 (hV ▸ mem_univ x' : x' ∈ ⋃₀ V)
      exact mem_sUnion.2 ⟨f '' v, mem_image_of_mem _ hv, mem_image_of_mem _ hx'⟩
    · refine TopologyByExample.locallyFinite_subtype_iff.2 fun x ↦ ?_
      obtain ⟨x', rfl⟩ := hs x
      obtain ⟨t, ht, htf⟩ := TopologyByExample.locallyFinite_subtype_iff.1 hVf x'
      obtain ⟨t', ht't, ht'o, hx't'⟩ := mem_nhds_iff.1 ht
      have hfin : {v ∈ V | (v ∩ t').Nonempty}.Finite :=
        htf.subset fun v hv ↦ ⟨hv.1, hv.2.mono (inter_subset_inter_right _ ht't)⟩
      refine ⟨f '' t', ho.image_mem_nhds (ht'o.mem_nhds hx't'), (hfin.image (image f)).subset ?_⟩
      rintro _ ⟨⟨v, hv, rfl⟩, _, ⟨a, ha, rfl⟩, b, hb, hab⟩
      exact ⟨v, ⟨hv, b, hf.mem_of_isOpen_of_eq (hVo v hv) hab.symm ha, hb⟩, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨_, ⟨u, hu, rfl⟩, hvu⟩ := hVU v hv
      exact ⟨u, hu, (image_mono hvu).trans (image_preimage_subset f u)⟩
  · obtain ⟨V, hVo, hV, hVf, hVU⟩ := h (image f '' U')
      (forall_mem_image.2 fun u hu ↦ ho _ (hU'o u hu)) (by
        refine eq_univ_of_forall fun x ↦ ?_
        obtain ⟨x', rfl⟩ := hs x
        obtain ⟨u, hu, hx'⟩ := mem_sUnion.1 (hU' ▸ mem_univ x' : x' ∈ ⋃₀ U')
        exact mem_sUnion.2 ⟨f '' u, mem_image_of_mem _ hu, mem_image_of_mem _ hx'⟩)
    refine ⟨preimage f '' V, forall_mem_image.2 fun v hv ↦ (hVo v hv).preimage hf.continuous,
      ?_, ?_, ?_⟩
    · rw [sUnion_image, ← preimage_iUnion₂, ← sUnion_eq_biUnion, hV, preimage_univ]
    · refine TopologyByExample.locallyFinite_subtype_iff.2 fun x' ↦ ?_
      obtain ⟨t, ht, htf⟩ := TopologyByExample.locallyFinite_subtype_iff.1 hVf (f x')
      refine ⟨f ⁻¹' t, hf.continuous.continuousAt.preimage_mem_nhds ht,
        (htf.image (preimage f)).subset ?_⟩
      rintro _ ⟨⟨v, hv, rfl⟩, z, hzv, hzt⟩
      exact ⟨v, ⟨hv, f z, hzv, hzt⟩, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨_, ⟨u, hu, rfl⟩, hvu⟩ := hVU v hv
      refine ⟨u, hu, fun a ha ↦ ?_⟩
      obtain ⟨b, hb, hab⟩ := hvu ha
      exact hf.mem_of_isOpen_of_eq (hU'o u hu) hab hb

end Topology.IsInducing

namespace TopologyByExample

/-! ### Wedge sum: compactness and paracompactness -/

namespace WedgeAt

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}

/-- A wedge sum `WedgeAt X Y x₀ y₀` is compact if and only if both summands are compact. -/
theorem compactSpace_iff :
    CompactSpace (WedgeAt X Y x₀ y₀) ↔ CompactSpace X ∧ CompactSpace Y := by
  constructor
  · intro _
    have hL : Surjective (retractLeft (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)) :=
      fun x ↦ ⟨inl x, retractLeft_inl x⟩
    have hR : Surjective (retractRight (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)) :=
      fun y ↦ ⟨inr y, retractRight_inr y⟩
    exact ⟨hL.compactSpace continuous_retractLeft, hR.compactSpace continuous_retractRight⟩
  · rintro ⟨_, _⟩
    rw [← isCompact_univ_iff, ← range_inl_union_range_inr (x₀ := x₀) (y₀ := y₀)]
    exact (isCompact_range continuous_inl).union (isCompact_range continuous_inr)

/-- A wedge sum at closed basepoints is paracompact if and only if both summands are
paracompact. -/
theorem paracompactSpace_iff (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    ParacompactSpace (WedgeAt X Y x₀ y₀) ↔ ParacompactSpace X ∧ ParacompactSpace Y := by
  classical
  constructor
  · intro _
    exact ⟨(isClosedEmbedding_inl (x₀ := x₀) hy₀).paracompactSpace,
      (isClosedEmbedding_inr (y₀ := y₀) hx₀).paracompactSpace⟩
  · rintro ⟨hPX, hPY⟩
    refine paracompactSpace_iff_sets.2 fun U hUo hU ↦ ?_
    obtain ⟨VX, hVXo, hVXcov, hVXlf, hVXref⟩ := paracompactSpace_iff_sets.1 hPX
      (preimage (inl (x₀ := x₀) (y₀ := y₀)) '' U)
      (forall_mem_image.2 fun u hu ↦ (hUo u hu).preimage continuous_inl)
      (by rw [sUnion_image, ← preimage_iUnion₂, ← sUnion_eq_biUnion, hU, preimage_univ])
    obtain ⟨VY, hVYo, hVYcov, hVYlf, hVYref⟩ := paracompactSpace_iff_sets.1 hPY
      (preimage (inr (x₀ := x₀) (y₀ := y₀)) '' U)
      (forall_mem_image.2 fun u hu ↦ (hUo u hu).preimage continuous_inr)
      (by rw [sUnion_image, ← preimage_iUnion₂, ← sUnion_eq_biUnion, hU, preimage_univ])
    have hUX : ∀ v ∈ VX, ∃ u ∈ U, v ⊆ inl (x₀ := x₀) (y₀ := y₀) ⁻¹' u := fun v hv ↦ by
      obtain ⟨_, ⟨u, hu, rfl⟩, hvu⟩ := hVXref v hv
      exact ⟨u, hu, hvu⟩
    have hUY : ∀ v ∈ VY, ∃ u ∈ U, v ⊆ inr (x₀ := x₀) (y₀ := y₀) ⁻¹' u := fun v hv ↦ by
      obtain ⟨_, ⟨u, hu, rfl⟩, hvu⟩ := hVYref v hv
      exact ⟨u, hu, hvu⟩
    choose! uX huX hvX using hUX
    choose! uY huY hvY using hUY
    let FX : Set (Set X) := {v ∈ VX | x₀ ∈ v}
    let FY : Set (Set Y) := {v ∈ VY | y₀ ∈ v}
    have hFXfin : FX.Finite := by
      obtain ⟨t, ht, htf⟩ := locallyFinite_subtype_iff.1 hVXlf x₀
      exact htf.subset fun v ⟨hv, hv0⟩ ↦ ⟨hv, x₀, hv0, mem_of_mem_nhds ht⟩
    have hFYfin : FY.Finite := by
      obtain ⟨t, ht, htf⟩ := locallyFinite_subtype_iff.1 hVYlf y₀
      exact htf.subset fun v ⟨hv, hv0⟩ ↦ ⟨hv, y₀, hv0, mem_of_mem_nhds ht⟩
    let liftX (v : Set X) : Set (WedgeAt X Y x₀ y₀) :=
      inl '' v ∪ inr '' (inr ⁻¹' uX v)
    let liftY (v : Set Y) : Set (WedgeAt X Y x₀ y₀) :=
      inl '' (inl ⁻¹' uY v) ∪ inr '' v
    let W₁ : Set (Set (WedgeAt X Y x₀ y₀)) :=
      (fun v ↦ inl '' v) '' {v ∈ VX | x₀ ∉ v}
    let W₂ : Set (Set (WedgeAt X Y x₀ y₀)) := liftX '' FX
    let W₃ : Set (Set (WedgeAt X Y x₀ y₀)) :=
      (fun v ↦ inr '' v) '' {v ∈ VY | y₀ ∉ v}
    let W₄ : Set (Set (WedgeAt X Y x₀ y₀)) := liftY '' FY
    refine ⟨(W₁ ∪ W₂) ∪ (W₃ ∪ W₄), ?_, ?_, ?_, ?_⟩
    · rintro w ((⟨v, ⟨hv, hv0⟩, rfl⟩ | ⟨v, ⟨hv, hv0⟩, rfl⟩) |
        (⟨v, ⟨hv, hv0⟩, rfl⟩ | ⟨v, ⟨hv, hv0⟩, rfl⟩))
      · exact isOpen_image_inl_of_notMem (hVXo v hv) hv0
      · have hglue : (glue : WedgeAt X Y x₀ y₀) ∈ uX v := by
          simpa only [mem_preimage, inl_base] using hvX v hv hv0
        exact isOpen_union_image (hVXo v hv) ((hUo _ (huX v hv)).preimage continuous_inr) hv0
          (by simpa only [mem_preimage, inr_base] using hglue)
      · exact isOpen_image_inr_of_notMem (hVYo v hv) hv0
      · have hglue : (glue : WedgeAt X Y x₀ y₀) ∈ uY v := by
          simpa only [mem_preimage, inr_base] using hvY v hv hv0
        exact isOpen_union_image ((hUo _ (huY v hv)).preimage continuous_inl) (hVYo v hv)
          (by simpa only [mem_preimage, inl_base] using hglue) hv0
    · refine eq_univ_of_forall fun z ↦ ?_
      cases z with
      | glue =>
        obtain ⟨v, hv, hx0v⟩ := mem_sUnion.1 (hVXcov.symm ▸ mem_univ x₀ : x₀ ∈ ⋃₀ VX)
        exact mem_sUnion.2 ⟨liftX v, Or.inl (Or.inr ⟨v, ⟨hv, hx0v⟩, rfl⟩),
          Or.inl ⟨x₀, hx0v, inl_base⟩⟩
      | left x =>
        obtain ⟨v, hv, hxv⟩ := mem_sUnion.1 (hVXcov.symm ▸ mem_univ x.val : x.val ∈ ⋃₀ VX)
        by_cases hx0v : x₀ ∈ v
        · exact mem_sUnion.2 ⟨liftX v, Or.inl (Or.inr ⟨v, ⟨hv, hx0v⟩, rfl⟩),
            Or.inl ⟨x.val, hxv, inl_of_ne x.property⟩⟩
        · exact mem_sUnion.2 ⟨inl '' v, Or.inl (Or.inl ⟨v, ⟨hv, hx0v⟩, rfl⟩),
            ⟨x.val, hxv, inl_of_ne x.property⟩⟩
      | right y =>
        obtain ⟨v, hv, hyv⟩ := mem_sUnion.1 (hVYcov.symm ▸ mem_univ y.val : y.val ∈ ⋃₀ VY)
        by_cases hy0v : y₀ ∈ v
        · exact mem_sUnion.2 ⟨liftY v, Or.inr (Or.inr ⟨v, ⟨hv, hy0v⟩, rfl⟩),
            Or.inr ⟨y.val, hyv, inr_of_ne y.property⟩⟩
        · exact mem_sUnion.2 ⟨inr '' v, Or.inr (Or.inl ⟨v, ⟨hv, hy0v⟩, rfl⟩),
            ⟨y.val, hyv, inr_of_ne y.property⟩⟩
    · refine locallyFinite_subtype_iff.2 fun z ↦ ?_
      have hW₂fin : W₂.Finite := hFXfin.image liftX
      have hW₄fin : W₄.Finite := hFYfin.image liftY
      cases z with
      | glue =>
        obtain ⟨tX, htX, htfX⟩ := locallyFinite_subtype_iff.1 hVXlf x₀
        obtain ⟨tY, htY, htfY⟩ := locallyFinite_subtype_iff.1 hVYlf y₀
        obtain ⟨oX, hoXtX, hoXo, hx0oX⟩ := mem_nhds_iff.1 htX
        obtain ⟨oY, hoYtY, hoYo, hy0oY⟩ := mem_nhds_iff.1 htY
        let N : Set (WedgeAt X Y x₀ y₀) := inl '' oX ∪ inr '' oY
        have hNo : IsOpen N := isOpen_union_image hoXo hoYo hx0oX hy0oY
        have hglueN : (glue : WedgeAt X Y x₀ y₀) ∈ N := Or.inl ⟨x₀, hx0oX, inl_base⟩
        refine ⟨N, hNo.mem_nhds hglueN,
          (((htfX.image (image inl)).union hW₂fin).union
            ((htfY.image (image inr)).union hW₄fin)).subset ?_⟩
        rintro w ⟨(hw1 | hw2) | (hw3 | hw4), y, hyw, hyN⟩
        · obtain ⟨v, ⟨hv, hv0⟩, rfl⟩ := hw1
          obtain ⟨x, hxv, rfl⟩ := hyw
          refine Or.inl (Or.inl ⟨v, ⟨hv, x, hxv, ?_⟩, rfl⟩)
          rcases hyN with ⟨x', hx'o, hxx'⟩ | ⟨y', hy'o, hxy'⟩
          · exact hoXtX (inl_injective hxx' ▸ hx'o)
          · exact False.elim (hv0 ((inl_eq_inr_iff.mp hxy'.symm).1 ▸ hxv))
        · exact Or.inl (Or.inr hw2)
        · obtain ⟨v, ⟨hv, hv0⟩, rfl⟩ := hw3
          obtain ⟨y', hy'v, rfl⟩ := hyw
          refine Or.inr (Or.inl ⟨v, ⟨hv, y', hy'v, ?_⟩, rfl⟩)
          rcases hyN with ⟨x', hx'o, hxy'⟩ | ⟨y'', hy''o, hyy''⟩
          · exact False.elim (hv0 ((inl_eq_inr_iff.mp hxy').2 ▸ hy'v))
          · exact hoYtY (inr_injective hyy'' ▸ hy''o)
        · exact Or.inr (Or.inr hw4)
      | left x =>
        obtain ⟨tX, htX, htfX⟩ := locallyFinite_subtype_iff.1 hVXlf x.val
        obtain ⟨oX, hoXtX, hoXo, hxoX⟩ := mem_nhds_iff.1 htX
        let oX' : Set X := oX ∩ {x₀}ᶜ
        have hoX'o : IsOpen oX' := hoXo.inter hx₀.isOpen_compl
        have hxoX' : x.val ∈ oX' := ⟨hxoX, x.property⟩
        have hx0not : x₀ ∉ oX' := fun h ↦ h.2 rfl
        let N : Set (WedgeAt X Y x₀ y₀) := inl '' oX'
        have hNo : IsOpen N := isOpen_image_inl_of_notMem hoX'o hx0not
        have hxN : left x ∈ N := ⟨x.val, hxoX', inl_of_ne x.property⟩
        refine ⟨N, hNo.mem_nhds hxN,
          (((htfX.image (image inl)).union hW₂fin).union hW₄fin).subset ?_⟩
        rintro w ⟨(hw1 | hw2) | (hw3 | hw4), y, hyw, hyN⟩
        · obtain ⟨v, ⟨hv, hv0⟩, rfl⟩ := hw1
          obtain ⟨a, hav, rfl⟩ := hyw
          obtain ⟨b, hbo, hba⟩ := hyN
          have hab : a = b := inl_injective hba.symm
          exact Or.inl (Or.inl ⟨v, ⟨hv, a, hav, hoXtX (hab ▸ hbo.1)⟩, rfl⟩)
        · exact Or.inl (Or.inr hw2)
        · obtain ⟨v, ⟨_, hv0⟩, rfl⟩ := hw3
          obtain ⟨a, hav, rfl⟩ := hyw
          obtain ⟨b, hbo, hba⟩ := hyN
          exact False.elim (hbo.2 (inl_eq_inr_iff.mp hba).1)
        · exact Or.inr hw4
      | right y =>
        obtain ⟨tY, htY, htfY⟩ := locallyFinite_subtype_iff.1 hVYlf y.val
        obtain ⟨oY, hoYtY, hoYo, hyoY⟩ := mem_nhds_iff.1 htY
        let oY' : Set Y := oY ∩ {y₀}ᶜ
        have hoY'o : IsOpen oY' := hoYo.inter hy₀.isOpen_compl
        have hyoY' : y.val ∈ oY' := ⟨hyoY, y.property⟩
        have hy0not : y₀ ∉ oY' := fun h ↦ h.2 rfl
        let N : Set (WedgeAt X Y x₀ y₀) := inr '' oY'
        have hNo : IsOpen N := isOpen_image_inr_of_notMem hoY'o hy0not
        have hyN : right y ∈ N := ⟨y.val, hyoY', inr_of_ne y.property⟩
        refine ⟨N, hNo.mem_nhds hyN,
          (((htfY.image (image inr)).union hW₂fin).union hW₄fin).subset ?_⟩
        rintro w ⟨(hw1 | hw2) | (hw3 | hw4), z', hz'w, hz'N⟩
        · obtain ⟨v, ⟨_, hv0⟩, rfl⟩ := hw1
          obtain ⟨a, hav, rfl⟩ := hz'w
          obtain ⟨b, hbo, hba⟩ := hz'N
          exact False.elim (hbo.2 (inl_eq_inr_iff.mp hba.symm).2)
        · exact Or.inl (Or.inr hw2)
        · obtain ⟨v, ⟨hv, hv0⟩, rfl⟩ := hw3
          obtain ⟨a, hav, rfl⟩ := hz'w
          obtain ⟨b, hbo, hba⟩ := hz'N
          have hab : a = b := inr_injective hba.symm
          exact Or.inl (Or.inl ⟨v, ⟨hv, a, hav, hoYtY (hab ▸ hbo.1)⟩, rfl⟩)
        · exact Or.inr hw4
    · rintro w ((⟨v, ⟨hv, _⟩, rfl⟩ | ⟨v, ⟨hv, _⟩, rfl⟩) |
        (⟨v, ⟨hv, _⟩, rfl⟩ | ⟨v, ⟨hv, _⟩, rfl⟩))
      · exact ⟨uX v, huX v hv, image_subset_iff.2 (hvX v hv)⟩
      · exact ⟨uX v, huX v hv, union_subset (image_subset_iff.2 (hvX v hv))
          (image_preimage_subset _ _)⟩
      · exact ⟨uY v, huY v hv, image_subset_iff.2 (hvY v hv)⟩
      · exact ⟨uY v, huY v hv, union_subset (image_preimage_subset _ _)
          (image_subset_iff.2 (hvY v hv))⟩

end WedgeAt

namespace ClosedPointWedge

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable [hX : HasClosedPoint X] [hY : HasClosedPoint Y]

/-- A closed-point wedge sum is compact if and only if both summands are compact. -/
theorem compactSpace_iff :
    CompactSpace (ClosedPointWedge X Y) ↔ CompactSpace X ∧ CompactSpace Y :=
  (Homeomorph.compactSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans WedgeAt.compactSpace_iff

/-- A closed-point wedge sum is paracompact if and only if both summands are paracompact. -/
theorem paracompactSpace_iff :
    ParacompactSpace (ClosedPointWedge X Y) ↔ ParacompactSpace X ∧ ParacompactSpace Y :=
  (Homeomorph.paracompactSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    (WedgeAt.paracompactSpace_iff (isClosed_canonicalBasepoint hX) (isClosed_canonicalBasepoint hY))

end ClosedPointWedge

/-! ### Single-point blow-up, tail blow-up, and loop blow-up -/

namespace PointBlowUp

variable {X : Type u} [TopologicalSpace X] {p : X}

/-- Compactness is preserved and reflected by `PointBlowUp`. -/
theorem compactSpace_iff : CompactSpace (PointBlowUp X p) ↔ CompactSpace X :=
  isInducing_retract.compactSpace_iff_of_surjective retract_surjective

/-- Paracompactness is preserved and reflected by `PointBlowUp`. -/
theorem paracompactSpace_iff : ParacompactSpace (PointBlowUp X p) ↔ ParacompactSpace X :=
  isInducing_retract.paracompactSpace_iff_of_surjective retract_surjective

end PointBlowUp

namespace IndiscreteTailBlowUp

variable {X : Type u} [TopologicalSpace X] [hX : HasClosedPoint X]

/-- Compactness is preserved and reflected by `IndiscreteTailBlowUp`. -/
theorem compactSpace_iff : CompactSpace (IndiscreteTailBlowUp X) ↔ CompactSpace X := by
  rw [Homeomorph.compactSpace_iff (equivBlowUp (X := X)), PointBlowUp.compactSpace_iff,
    WedgeAt.compactSpace_iff]
  exact and_iff_left inferInstance

/-- Paracompactness is preserved and reflected by `IndiscreteTailBlowUp`. -/
theorem paracompactSpace_iff : ParacompactSpace (IndiscreteTailBlowUp X) ↔ ParacompactSpace X := by
  rw [Homeomorph.paracompactSpace_iff (equivBlowUp (X := X)), PointBlowUp.paracompactSpace_iff,
    WedgeAt.paracompactSpace_iff
      (ClosedPointWedge.isClosed_canonicalBasepoint hX) isClosed_singleton]
  exact and_iff_left inferInstance

end IndiscreteTailBlowUp

namespace IndiscreteLoopBlowUp

variable {X : Type u} [TopologicalSpace X] [hX : HasClosedPoint X]

/-- Compactness is preserved and reflected by `IndiscreteLoopBlowUp`. -/
theorem compactSpace_iff : CompactSpace (IndiscreteLoopBlowUp X) ↔ CompactSpace X := by
  rw [Homeomorph.compactSpace_iff (equivBlowUp (X := X)), PointBlowUp.compactSpace_iff,
    WedgeAt.compactSpace_iff]
  exact and_iff_left inferInstance

/-- Paracompactness is preserved and reflected by `IndiscreteLoopBlowUp`. -/
theorem paracompactSpace_iff : ParacompactSpace (IndiscreteLoopBlowUp X) ↔ ParacompactSpace X := by
  rw [Homeomorph.paracompactSpace_iff (equivBlowUp (X := X)), PointBlowUp.paracompactSpace_iff,
    WedgeAt.paracompactSpace_iff
      (ClosedPointWedge.isClosed_canonicalBasepoint hX) isClosed_singleton]
  exact and_iff_left inferInstance

end IndiscreteLoopBlowUp

/-! ### Pathless cone: compactness and paracompactness -/

namespace PathlessCone

variable {X : Type u} [TopologicalSpace X]

/-- Embed a closed positive-height slab `X × [δ, ⊤]` into `PathlessCone X`. -/
private def slabMap' (δ : LexicographicHilbertCube) (hδ : ⊥ < δ)
    (p : X × Ici δ) : PathlessCone X :=
  of (p.1, ⟨p.2.val, lt_of_lt_of_le hδ p.2.property⟩)

private theorem isEmbedding_slabMap' (δ : LexicographicHilbertCube) (hδ : ⊥ < δ) :
    IsEmbedding (slabMap' (X := X) δ hδ) := by
  have hsub : Ici δ ⊆ Ioi (⊥ : LexicographicHilbertCube) := fun _ ht ↦ lt_of_lt_of_le hδ ht
  exact isOpenEmbedding_of.isEmbedding.comp
    (IsEmbedding.id.prodMap (IsEmbedding.inclusion hsub))

omit [TopologicalSpace X] in
private theorem range_slabMap' (δ : LexicographicHilbertCube) (hδ : ⊥ < δ) :
    range (slabMap' (X := X) δ hδ) = {z | δ ≤ height z} := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩; exact p.2.property
  · intro hz
    cases z with
    | none => exact False.elim (hδ.not_ge hz)
    | some p => exact ⟨(p.1, ⟨p.2.val, hz⟩), rfl⟩

/-- The uniform cone with lexicographic height is compact if and only if its base is compact. -/
theorem compactSpace_iff : CompactSpace (PathlessCone X) ↔ CompactSpace X := by
  classical
  constructor
  · intro _
    exact isClosedEmbedding_base.compactSpace
  · intro _
    refine ⟨isCompact_of_finite_subcover fun {ι} U hUo hU ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hU (mem_univ (apex : PathlessCone X)))
    obtain ⟨ε, hε, hstrip⟩ := exists_strip_subset ((hUo i₀).mem_nhds hi₀)
    have hIci : CompactSpace (Ici ε) :=
      isCompact_iff_compactSpace.mp isClosed_Ici.isCompact
    have hScomp : IsCompact {z : PathlessCone X | ε ≤ height z} := by
      rw [← range_slabMap' ε hε]
      exact isCompact_range (isEmbedding_slabMap' ε hε).continuous
    obtain ⟨t, ht⟩ := hScomp.elim_finite_subcover U hUo fun z _ ↦ hU (mem_univ z)
    refine ⟨insert i₀ t, fun z _ ↦ ?_⟩
    by_cases hz : height z < ε
    · exact mem_iUnion₂.2 ⟨i₀, Finset.mem_insert_self _ _, hstrip hz⟩
    · obtain ⟨i, hit, hzi⟩ := mem_iUnion₂.1 (ht (not_lt.mp hz))
      exact mem_iUnion₂.2 ⟨i, Finset.mem_insert_of_mem hit, hzi⟩

/-- The uniform cone with lexicographic height is paracompact if and only if its base is
paracompact. -/
theorem paracompactSpace_iff : ParacompactSpace (PathlessCone X) ↔ ParacompactSpace X := by
  constructor
  · intro _
    exact isClosedEmbedding_base.paracompactSpace
  · intro _
    refine paracompactSpace_iff_sets.2 fun U hUo hU ↦ ?_
    obtain ⟨u₀, hu₀, hapex⟩ := mem_sUnion.1 (hU.symm ▸ mem_univ (apex : PathlessCone X))
    obtain ⟨ε, hε, hstrip⟩ := exists_strip_subset ((hUo u₀ hu₀).mem_nhds hapex)
    obtain ⟨δ, hδ0, hδε⟩ := exists_between hε
    let S : Set (PathlessCone X) := {z | δ ≤ height z}
    let O : Set (PathlessCone X) := {z | δ < height z}
    have hOo : IsOpen O := isOpen_lt continuous_const continuous_height
    have hOS : O ⊆ S := fun _ (h : δ < _) ↦ le_of_lt h
    have hIci : CompactSpace (Ici δ) :=
      isCompact_iff_compactSpace.mp isClosed_Ici.isCompact
    have hPprod : ParacompactSpace (X × Ici δ) := inferInstance
    have hPS : ParacompactSpace S := by
      have he : X × Ici δ ≃ₜ S :=
        (isEmbedding_slabMap' (X := X) δ hδ0).toHomeomorph.trans
          (Homeomorph.setCongr (range_slabMap' (X := X) δ hδ0))
      exact (Homeomorph.paracompactSpace_iff he).1 hPprod
    obtain ⟨VS, hVSo, hVScov, hVSlf, hVSref⟩ := paracompactSpace_iff_sets.1 hPS
      (preimage (Subtype.val : S → PathlessCone X) '' U)
      (forall_mem_image.2 fun u hu ↦ (hUo u hu).preimage continuous_subtype_val)
      (by rw [sUnion_image, ← preimage_iUnion₂, ← sUnion_eq_biUnion, hU, preimage_univ])
    let φ (v : Set S) : Set (PathlessCone X) := Subtype.val '' v ∩ O
    let strip : Set (PathlessCone X) := {z | height z < ε}
    refine ⟨insert strip (φ '' VS), ?_, ?_, ?_, ?_⟩
    · rintro w (rfl | ⟨v, hv, rfl⟩)
      · exact isOpen_lt continuous_height continuous_const
      · obtain ⟨W, hWo, hWv⟩ := isOpen_induced_iff.1 (hVSo v hv)
        have heq : φ v = W ∩ O := by
          ext z
          constructor
          · rintro ⟨⟨s, hsv, rfl⟩, hzO⟩
            rw [← hWv] at hsv
            exact ⟨hsv, hzO⟩
          · rintro ⟨hzW, hzO⟩
            refine ⟨⟨⟨z, hOS hzO⟩, ?_, rfl⟩, hzO⟩
            rw [← hWv]
            exact hzW
        rw [heq]
        exact hWo.inter hOo
    · refine eq_univ_of_forall fun z ↦ ?_
      by_cases hz : height z < ε
      · exact mem_sUnion.2 ⟨strip, mem_insert _ _, hz⟩
      · have hzO : z ∈ O := lt_of_lt_of_le hδε (not_lt.mp hz)
        obtain ⟨v, hv, hzv⟩ := mem_sUnion.1
          (hVScov.symm ▸ mem_univ (⟨z, hOS hzO⟩ : S) : (⟨z, hOS hzO⟩ : S) ∈ ⋃₀ VS)
        exact mem_sUnion.2 ⟨φ v, mem_insert_of_mem _ (mem_image_of_mem _ hv),
          ⟨⟨z, hOS hzO⟩, hzv, rfl⟩, hzO⟩
    · refine locallyFinite_subtype_iff.2 fun z ↦ ?_
      by_cases hz : height z < δ
      · refine ⟨{w | height w < δ}, (isOpen_lt continuous_height continuous_const).mem_nhds hz,
          (finite_singleton strip).subset ?_⟩
        rintro w ⟨rfl | ⟨v, _, rfl⟩, y, hyw, hyt⟩
        · exact mem_singleton _
        · exact False.elim (lt_asymm (show height y < δ from hyt) (show δ < height y from hyw.2))
      · have hzS : z ∈ S := not_lt.mp hz
        obtain ⟨tS, htS, htf⟩ := locallyFinite_subtype_iff.1 hVSlf ⟨z, hzS⟩
        obtain ⟨t, ht, htSub⟩ := mem_nhds_induced Subtype.val ⟨z, hzS⟩ tS |>.1 htS
        refine ⟨t, ht, ((htf.image φ).insert strip).subset ?_⟩
        rintro w ⟨rfl | ⟨v, hv, rfl⟩, y, hyw, hyt⟩
        · exact mem_insert _ _
        · refine mem_insert_of_mem _ ⟨v, ⟨hv, ⟨y, hOS hyw.2⟩, ?_, htSub hyt⟩, rfl⟩
          obtain ⟨s, hsv, hsy⟩ := hyw.1
          rwa [show (⟨y, hOS hyw.2⟩ : S) = s from Subtype.ext hsy.symm]
    · rintro w (rfl | ⟨v, hv, rfl⟩)
      · exact ⟨u₀, hu₀, hstrip⟩
      · obtain ⟨_, ⟨u, hu, rfl⟩, hvu⟩ := hVSref v hv
        exact ⟨u, hu, inter_subset_left.trans (image_subset_iff.2 hvu)⟩

end PathlessCone

/-! ### Uniform-height cone: compactness, paracompactness, normality, and perfect normality -/

namespace UniformCone

variable {X : Type u} [TopologicalSpace X]

/-- The uniform-height cone is compact if and only if its base is compact. -/
theorem compactSpace_iff : CompactSpace (UniformCone X) ↔ CompactSpace X := by
  classical
  constructor
  · intro _
    exact isClosedEmbedding_base.compactSpace
  · intro _
    refine ⟨isCompact_of_finite_subcover fun {ι} U hUo hU ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hU (mem_univ (apex : UniformCone X)))
    obtain ⟨ε, hε, hstrip⟩ := exists_strip_subset ((hUo i₀).mem_nhds hi₀)
    have hIcc : CompactSpace (Icc ε 1) :=
      isCompact_iff_compactSpace.mp isCompact_Icc
    have hScomp : IsCompact {z : UniformCone X | ε ≤ height z} := by
      rw [← range_slabMap ε hε]
      exact isCompact_range (isEmbedding_slabMap ε hε).continuous
    obtain ⟨t, ht⟩ := hScomp.elim_finite_subcover U hUo fun z _ ↦ hU (mem_univ z)
    refine ⟨insert i₀ t, fun z _ ↦ ?_⟩
    by_cases hz : height z < ε
    · exact mem_iUnion₂.2 ⟨i₀, Finset.mem_insert_self _ _, hstrip hz⟩
    · obtain ⟨i, hit, hzi⟩ := mem_iUnion₂.1 (ht (not_lt.mp hz))
      exact mem_iUnion₂.2 ⟨i, Finset.mem_insert_of_mem hit, hzi⟩

/-- The uniform-height cone is paracompact if and only if its base is paracompact. -/
theorem paracompactSpace_iff : ParacompactSpace (UniformCone X) ↔ ParacompactSpace X := by
  constructor
  · intro _
    exact isClosedEmbedding_base.paracompactSpace
  · intro _
    refine paracompactSpace_iff_sets.2 fun U hUo hU ↦ ?_
    obtain ⟨u₀, hu₀, hapex⟩ := mem_sUnion.1 (hU.symm ▸ mem_univ (apex : UniformCone X))
    obtain ⟨ε, hε, hstrip⟩ := exists_strip_subset ((hUo u₀ hu₀).mem_nhds hapex)
    let δ : ℝ := ε / 2
    have hδ0 : 0 < δ := half_pos hε
    have hδε : δ < ε := half_lt_self hε
    let S : Set (UniformCone X) := {z | δ ≤ height z}
    let O : Set (UniformCone X) := {z | δ < height z}
    have hOo : IsOpen O := isOpen_lt continuous_const continuous_height
    have hOS : O ⊆ S := fun _ (h : δ < _) ↦ le_of_lt h
    have hIcc : CompactSpace (Icc δ 1) :=
      isCompact_iff_compactSpace.mp isCompact_Icc
    have hPprod : ParacompactSpace (X × Icc δ 1) := inferInstance
    have hPS : ParacompactSpace S := by
      have he : X × Icc δ 1 ≃ₜ S :=
        (isEmbedding_slabMap (X := X) δ hδ0).toHomeomorph.trans
          (Homeomorph.setCongr (range_slabMap (X := X) δ hδ0))
      exact (Homeomorph.paracompactSpace_iff he).1 hPprod
    obtain ⟨VS, hVSo, hVScov, hVSlf, hVSref⟩ := paracompactSpace_iff_sets.1 hPS
      (preimage (Subtype.val : S → UniformCone X) '' U)
      (forall_mem_image.2 fun u hu ↦ (hUo u hu).preimage continuous_subtype_val)
      (by rw [sUnion_image, ← preimage_iUnion₂, ← sUnion_eq_biUnion, hU, preimage_univ])
    let φ (v : Set S) : Set (UniformCone X) := Subtype.val '' v ∩ O
    let strip : Set (UniformCone X) := {z | height z < ε}
    refine ⟨insert strip (φ '' VS), ?_, ?_, ?_, ?_⟩
    · rintro w (rfl | ⟨v, hv, rfl⟩)
      · exact isOpen_lt continuous_height continuous_const
      · obtain ⟨W, hWo, hWv⟩ := isOpen_induced_iff.1 (hVSo v hv)
        have heq : φ v = W ∩ O := by
          ext z
          constructor
          · rintro ⟨⟨s, hsv, rfl⟩, hzO⟩
            rw [← hWv] at hsv
            exact ⟨hsv, hzO⟩
          · rintro ⟨hzW, hzO⟩
            refine ⟨⟨⟨z, hOS hzO⟩, ?_, rfl⟩, hzO⟩
            rw [← hWv]
            exact hzW
        rw [heq]
        exact hWo.inter hOo
    · refine eq_univ_of_forall fun z ↦ ?_
      by_cases hz : height z < ε
      · exact mem_sUnion.2 ⟨strip, mem_insert _ _, hz⟩
      · have hzO : z ∈ O := lt_of_lt_of_le hδε (not_lt.mp hz)
        obtain ⟨v, hv, hzv⟩ := mem_sUnion.1
          (hVScov.symm ▸ mem_univ (⟨z, hOS hzO⟩ : S) : (⟨z, hOS hzO⟩ : S) ∈ ⋃₀ VS)
        exact mem_sUnion.2 ⟨φ v, mem_insert_of_mem _ (mem_image_of_mem _ hv),
          ⟨⟨z, hOS hzO⟩, hzv, rfl⟩, hzO⟩
    · refine locallyFinite_subtype_iff.2 fun z ↦ ?_
      by_cases hz : height z < δ
      · refine ⟨{w | height w < δ}, (isOpen_lt continuous_height continuous_const).mem_nhds hz,
          (finite_singleton strip).subset ?_⟩
        rintro w ⟨rfl | ⟨v, _, rfl⟩, y, hyw, hyt⟩
        · exact mem_singleton _
        · exact False.elim (lt_asymm (show height y < δ from hyt) (show δ < height y from hyw.2))
      · have hzS : z ∈ S := not_lt.mp hz
        obtain ⟨tS, htS, htf⟩ := locallyFinite_subtype_iff.1 hVSlf ⟨z, hzS⟩
        obtain ⟨t, ht, htSub⟩ := mem_nhds_induced Subtype.val ⟨z, hzS⟩ tS |>.1 htS
        refine ⟨t, ht, ((htf.image φ).insert strip).subset ?_⟩
        rintro w ⟨rfl | ⟨v, hv, rfl⟩, y, hyw, hyt⟩
        · exact mem_insert _ _
        · refine mem_insert_of_mem _ ⟨v, ⟨hv, ⟨y, hOS hyw.2⟩, ?_, htSub hyt⟩, rfl⟩
          obtain ⟨s, hsv, hsy⟩ := hyw.1
          rwa [show (⟨y, hOS hyw.2⟩ : S) = s from Subtype.ext hsy.symm]
    · rintro w (rfl | ⟨v, hv, rfl⟩)
      · exact ⟨u₀, hu₀, hstrip⟩
      · obtain ⟨_, ⟨u, hu, rfl⟩, hvu⟩ := hVSref v hv
        exact ⟨u, hu, inter_subset_left.trans (image_subset_iff.2 hvu)⟩

/-- Helper: separating two disjoint closed sets in `UniformCone X` when `apex ∉ B` and every
closed positive-height slab `X × [δ, 1]` is normal. -/
private theorem separate_of_apex_notMem_right
    [NormalSpace X] [CountablyParacompactSpace X]
    {A B : Set (UniformCone X)} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) (hBapex : apex ∉ B) :
    ∃ U V : Set (UniformCone X), IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V := by
  obtain ⟨ε, hε, hstrip⟩ := exists_strip_subset (hB.isOpen_compl.mem_nhds hBapex)
  let δ : ℝ := ε / 2
  have hδ0 : 0 < δ := half_pos hε
  have hδε : δ < ε := half_lt_self hε
  let S : Set (UniformCone X) := {z | δ ≤ height z}
  let O : Set (UniformCone X) := {z | δ < height z}
  have hOo : IsOpen O := isOpen_lt continuous_const continuous_height
  have hOS : O ⊆ S := fun _ (h : δ < _) ↦ le_of_lt h
  have hIcc : CompactSpace (Icc δ 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hNprod : NormalSpace (X × Icc δ 1) :=
    normalSpace_prod_of_countablyParacompactSpace
  have hNS : NormalSpace S := by
    have he : X × Icc δ 1 ≃ₜ S :=
      (isEmbedding_slabMap (X := X) δ hδ0).toHomeomorph.trans
        (Homeomorph.setCongr (range_slabMap (X := X) δ hδ0))
    exact (Homeomorph.normalSpace_iff he).1 hNprod
  have hAS : IsClosed ((Subtype.val : S → UniformCone X) ⁻¹' A) :=
    hA.preimage continuous_subtype_val
  have hBS : IsClosed ((Subtype.val : S → UniformCone X) ⁻¹' B) :=
    hB.preimage continuous_subtype_val
  have hdisS : Disjoint ((Subtype.val : S → UniformCone X) ⁻¹' A)
      ((Subtype.val : S → UniformCone X) ⁻¹' B) := hAB.preimage Subtype.val
  obtain ⟨US, VS, hUSo, hVSo, hAUS, hBVS, hUVS⟩ := normal_separation hAS hBS hdisS
  obtain ⟨WU, hWUo, hWUS⟩ := isOpen_induced_iff.1 hUSo
  obtain ⟨WV, hWVo, hWVS⟩ := isOpen_induced_iff.1 hVSo
  refine ⟨{z | height z < δ} ∪ WU, WV ∩ O,
    (isOpen_lt continuous_height continuous_const).union hWUo, hWVo.inter hOo, ?_, ?_, ?_⟩
  · intro z hzA
    by_cases hz : height z < δ
    · exact Or.inl hz
    · have hzS : z ∈ S := not_lt.mp hz
      have : (⟨z, hzS⟩ : S) ∈ US := hAUS hzA
      rw [← hWUS] at this
      exact Or.inr this
  · intro z hzB
    have hze : ε ≤ height z := not_lt.mp fun h ↦ hstrip h hzB
    have hzO : z ∈ O := lt_of_lt_of_le hδε hze
    have : (⟨z, hOS hzO⟩ : S) ∈ VS := hBVS hzB
    rw [← hWVS] at this
    exact ⟨this, hzO⟩
  · rw [disjoint_left]
    rintro z (hzlt | hzWU) ⟨hzWV, hzO⟩
    · exact lt_asymm (show height z < δ from hzlt) (show δ < height z from hzO)
    · have hzS : z ∈ S := hOS hzO
      have h1 : (⟨z, hzS⟩ : S) ∈ US := by rwa [← hWUS]
      have h2 : (⟨z, hzS⟩ : S) ∈ VS := by rwa [← hWVS]
      exact disjoint_left.1 hUVS h1 h2

/-- If `X` is normal and countably paracompact, then `UniformCone X` is normal. -/
theorem normalSpace_of_countablyParacompactSpace
    [NormalSpace X] [CountablyParacompactSpace X] : NormalSpace (UniformCone X) := by
  refine ⟨fun A B hA hB hAB ↦ ?_⟩
  by_cases hBapex : apex ∈ B
  · have hAapex : apex ∉ A := fun h ↦ disjoint_left.1 hAB h hBapex
    obtain ⟨U, V, hU, hV, hBU, hAV, hUV⟩ :=
      separate_of_apex_notMem_right hB hA hAB.symm hAapex
    exact ⟨V, U, hV, hU, hAV, hBU, hUV.symm⟩
  · exact separate_of_apex_notMem_right hA hB hAB hBapex

/-- The uniform-height cone is perfectly normal if and only if its base is perfectly normal. -/
theorem perfectlyNormalSpace_iff :
    PerfectlyNormalSpace (UniformCone X) ↔ PerfectlyNormalSpace X := by
  refine ⟨fun _ ↦ perfectlyNormalSpace_of, fun hPN ↦ ?_⟩
  have : NormalSpace (UniformCone X) := normalSpace_of_countablyParacompactSpace
  refine ⟨fun F hF ↦ ?_⟩
  have hF0 : IsGδ ((of : X × ConeHeight → UniformCone X) ⁻¹' F) :=
    isGδ_closed_prod_of_secondCountable_right
      (fun K hK ↦ hK.isGδ) (fun K hK ↦ hK.isGδ) (hF.preimage continuous_of)
  obtain ⟨U, hUo, hUeq⟩ := hF0.eq_iInter_nat
  by_cases hapex : apex ∈ F
  · let V (n : ℕ) : Set (X × ConeHeight) := ⋂ k ≤ n, U k
    have hVo (n : ℕ) : IsOpen (V n) :=
      (finite_le_nat n).isOpen_biInter fun k _ ↦ hUo k
    let G (n : ℕ) : Set (UniformCone X) :=
      of '' V n ∪ {z | height z < 1 / ((n : ℝ) + 1)}
    have hGo (n : ℕ) : IsOpen (G n) :=
      (isOpen_image_of (hVo n)).union (isOpen_lt continuous_height continuous_const)
    have hFeq : F = ⋂ n : ℕ, G n := by
      ext z
      constructor
      · intro hzF
        refine mem_iInter.2 fun n ↦ ?_
        cases z with
        | none =>
          refine Or.inr ?_
          change (0 : ℝ) < 1 / ((n : ℝ) + 1)
          positivity
        | some p =>
          refine Or.inl ⟨p, mem_iInter₂.2 fun k _ ↦ ?_, rfl⟩
          have hp : p ∈ ⋂ m, U m := hUeq ▸ hzF
          exact mem_iInter.1 hp k
      · intro hzG
        cases z with
        | none => exact hapex
        | some p =>
          have hp : p ∈ ⋂ m, U m := by
            refine mem_iInter.2 fun m ↦ ?_
            obtain ⟨N, hN⟩ := exists_nat_one_div_lt p.2.property.1
            let n : ℕ := max m N
            have hle1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
              have hNle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by
                exact_mod_cast Nat.succ_le_succ (le_max_right m N)
              exact one_div_le_one_div_of_le (by positivity) hNle
            have hnotlt : ¬(p.2.val < 1 / ((n : ℝ) + 1)) := not_lt.2 (hle1.trans hN.le)
            rcases mem_iInter.1 hzG n with ⟨q, hq, hqp⟩ | hlt
            · rw [of_injective hqp] at hq
              exact mem_iInter₂.1 hq m (le_max_left m N)
            · exact False.elim (hnotlt hlt)
          rw [← hUeq] at hp
          exact hp
    rw [hFeq]
    exact .iInter fun n ↦ (hGo n).isGδ
  · have hFeq : F = ⋂ n : ℕ, of '' U n := by
      ext z
      constructor
      · intro hzF
        cases z with
        | none => exact False.elim (hapex hzF)
        | some p =>
          have hp : p ∈ ⋂ n, U n := hUeq ▸ hzF
          exact mem_iInter.2 fun n ↦ ⟨p, mem_iInter.1 hp n, rfl⟩
      · intro hzU
        cases z with
        | none =>
          obtain ⟨p, _, hp⟩ := mem_iInter.1 hzU 0
          exact False.elim (of_ne_apex p hp)
        | some p =>
          have hp : p ∈ ⋂ n, U n := mem_iInter.2 fun n ↦ by
            obtain ⟨q, hq, hqp⟩ := mem_iInter.1 hzU n
            exact of_injective hqp ▸ hq
          rw [← hUeq] at hp
          exact hp
    rw [hFeq]
    exact .iInter fun n ↦ (isOpen_image_of (hUo n)).isGδ

end UniformCone

/-! ### Products and countable powers: paracompactness transfers -/

section ProductParacompact

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- A product of a compact space and a paracompact space is paracompact. -/
theorem paracompactSpace_prod_of_compactSpace_left [CompactSpace X] [ParacompactSpace Y] :
    ParacompactSpace (X × Y) :=
  (Homeomorph.paracompactSpace_iff (Homeomorph.prodComm X Y)).2 inferInstance

/-- If `X × Y` is paracompact and `Y` has a closed point, then `X` is paracompact. -/
theorem paracompactSpace_of_prod_left [hY : HasClosedPoint Y] [ParacompactSpace (X × Y)] :
    ParacompactSpace X := by
  obtain ⟨y₀, hy₀⟩ := hY.exists_isClosed
  have hce : IsClosedEmbedding (fun x : X ↦ (x, y₀)) := by
    refine ⟨isEmbedding_prodMkLeft y₀, ?_⟩
    have hr : range (fun x : X ↦ (x, y₀)) = Prod.snd ⁻¹' {y₀} := by
      ext ⟨x, y⟩
      simp [eq_comm]
    rw [hr]
    exact hy₀.preimage continuous_snd
  exact hce.paracompactSpace

/-- If `X × Y` is paracompact and `X` has a closed point, then `Y` is paracompact. -/
theorem paracompactSpace_of_prod_right [hX : HasClosedPoint X] [ParacompactSpace (X × Y)] :
    ParacompactSpace Y := by
  obtain ⟨x₀, hx₀⟩ := hX.exists_isClosed
  have hce : IsClosedEmbedding (Prod.mk x₀ : Y → X × Y) := by
    refine ⟨isEmbedding_prodMkRight x₀, ?_⟩
    have hr : range (Prod.mk x₀ : Y → X × Y) = Prod.fst ⁻¹' {x₀} := by
      ext ⟨x, y⟩
      simp [eq_comm]
    rw [hr]
    exact hx₀.preimage continuous_fst
  exact hce.paracompactSpace

/-- If `Y` is indiscrete and nonempty, `X × Y` is paracompact if and only if `X` is. -/
theorem paracompactSpace_prod_iff_of_indiscreteTopology [IndiscreteTopology Y] [Nonempty Y] :
    ParacompactSpace (X × Y) ↔ ParacompactSpace X :=
  isInducing_fst_of_indiscreteTopology.paracompactSpace_iff_of_surjective Prod.fst_surjective

/-- If `X` is indiscrete and nonempty, `X × Y` is paracompact if and only if `Y` is. -/
theorem paracompactSpace_prod_iff_of_indiscreteTopology_left [IndiscreteTopology X] [Nonempty X] :
    ParacompactSpace (X × Y) ↔ ParacompactSpace Y :=
  (Homeomorph.paracompactSpace_iff (Homeomorph.prodComm X Y)).trans
    paracompactSpace_prod_iff_of_indiscreteTopology

/-- If the countable power `ℕ → X` is paracompact and `X` has a closed point, then `X` is
paracompact. -/
theorem paracompactSpace_of_paracompactSpace_pi_nat [hX : HasClosedPoint X]
    [ParacompactSpace (ℕ → X)] : ParacompactSpace X := by
  obtain ⟨x₀, hx₀⟩ := hX.exists_isClosed
  let f : X → (ℕ → X) := fun x n ↦ if n = 0 then x else x₀
  have hfc : Continuous f := continuous_pi fun n ↦ by
    by_cases hn : n = 0
    · convert continuous_id using 1
      ext x
      simp [f, hn]
    · convert continuous_const (y := x₀) using 1
      ext x
      simp [f, hn]
  have hfemb : IsEmbedding f :=
    ⟨.of_comp hfc (continuous_apply 0) IsInducing.id, fun a b hab ↦ by
      simpa only [f, ↓reduceIte] using congrFun hab 0⟩
  have hfrange : range f =
      ⋂ (n : {n : ℕ // n ≠ 0}), (Function.eval n.val : (ℕ → X) → X) ⁻¹' ({x₀} : Set X) := by
    ext g
    constructor
    · rintro ⟨x, rfl⟩
      refine mem_iInter.2 fun n ↦ ?_
      change f x n.val = x₀
      simp [f, n.property]
    · intro hg
      refine ⟨g 0, funext fun n ↦ ?_⟩
      by_cases hn : n = 0
      · simp [f, hn]
      · have hgn : g n = x₀ := mem_iInter.1 hg ⟨n, hn⟩
        simp [f, hn, hgn]
  have hce : IsClosedEmbedding f :=
    ⟨hfemb, hfrange ▸ isClosed_iInter fun n ↦ hx₀.preimage (continuous_apply n.val)⟩
  exact hce.paracompactSpace

end ProductParacompact

/-- If `X` is not compact, then its one-point compactification `OnePoint X` is not discrete. -/
theorem not_discreteTopology_onePoint_of_not_compactSpace {X : Type*} [TopologicalSpace X]
    (hX : ¬CompactSpace X) : ¬DiscreteTopology (OnePoint X) := by
  intro hD
  have hopen : IsOpen ({OnePoint.infty} : Set (OnePoint X)) := isOpen_discrete _
  have hcomp : IsCompact (((↑) : X → OnePoint X) ⁻¹' ({OnePoint.infty} : Set (OnePoint X))ᶜ) :=
    ((OnePoint.isOpen_iff_of_mem (rfl : OnePoint.infty ∈ ({OnePoint.infty} : Set (OnePoint X)))).mp
      hopen).2
  have huniv :
      ((↑) : X → OnePoint X) ⁻¹' ({OnePoint.infty} : Set (OnePoint X))ᶜ = (Set.univ : Set X) := by
    ext x
    simp
  rw [huniv] at hcomp
  exact hX ⟨hcomp⟩

end TopologyByExample
