/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Operators.Sum
public import LeanPool.TopologyByExample.Spaces.LongLexicographicOrdinals
public import LeanPool.TopologyByExample.Spaces.MillerAttachmentSpaces
public import LeanPool.TopologyByExample.Spaces.MillerDiamondCompactAttachment
public import LeanPool.TopologyByExample.Spaces.OmegaOnePlusOne
public import LeanPool.TopologyByExample.Spaces.StoneCechNaturals
public import LeanPool.TopologyByExample.Theorems.CompactParacompactProfiles
public import LeanPool.TopologyByExample.Theorems.KnasterDowkerBouquet
public import LeanPool.TopologyByExample.Theorems.OnePointCompletelyNormal
public import LeanPool.TopologyByExample.Theorems.SumCountablyMetacompact

/-!
# Remaining Hausdorff T₄/T₅ witness spaces for the 30-property study (Parcel 3D)

This file provides the Lean declarations for the four remaining spaces of Parcel 3D:

1. `TopologyByExample.LongLexicographicRayProfile`: top-level profile lemmas for the existing
   `LongLexicographicRay` (linearly orderable, connected, totally path disconnected, weakly locally
   compact, ω-bounded, not compact, not perfectly normal).
2. `TopologyByExample.KnasterOmegaOnePlusOneBouquet`: the Knaster–Kuratowski bouquet over `[0, ω₁]`,
   a ZFC paracompact, completely normal, non-perfectly-normal space with a dispersion point.
3. `TopologyByExample.S2MillerRefinements.MillerStoneCechNaturals`: under `CH`, the Miller
   attachment of `βℕ`, a paracompact, normal, non-completely-normal, dispersion-free biconnected
   space.
4. `TopologyByExample.S2MillerRefinements.MillerDiamondSum`: under `◇`, the Miller attachment of
   `OnePoint (SpaceOf D) ⊕ SpaceOf D`, a non-paracompact, completely normal, non-perfectly-normal,
   countably metacompact, dispersion-free biconnected space.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Cardinal

namespace TopologyByExample

/-! ### 1. Top-level profile lemmas for `LongLexicographicRay` -/

namespace LongLexicographicRayProfile

private theorem perfectlyNormalSpace_of_isInducing {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [PerfectlyNormalSpace Y]
    {f : X → Y} (hf : IsInducing f) : PerfectlyNormalSpace X := by
  have _ : CompletelyNormalSpace X :=
    let _ : CompletelyNormalSpace Y := inferInstance
    ⟨fun s t hst hts ↦ by
      have h1 : Disjoint (closure (f '' s)) (f '' t) := by
        refine disjoint_left.mpr fun y hy1 hy2 ↦ ?_
        obtain ⟨x, hxt, rfl⟩ := hy2
        have hxs : x ∈ closure s := by
          rw [hf.closure_eq_preimage_closure_image]
          exact hy1
        exact disjoint_left.mp hst hxs hxt
      have h2 : Disjoint (f '' s) (closure (f '' t)) := by
        refine disjoint_left.mpr fun y hy1 hy2 ↦ ?_
        obtain ⟨x, hxs, rfl⟩ := hy1
        have hxt : x ∈ closure t := by
          rw [hf.closure_eq_preimage_closure_image]
          exact hy2
        exact disjoint_right.mp hts hxt hxs
      obtain ⟨U, V, hUo, hVo, hsU, htV, hUV⟩ :=
        separatedNhds_iff_disjoint.mpr (CompletelyNormalSpace.completely_normal h1 h2)
      exact separatedNhds_iff_disjoint.mp ⟨f ⁻¹' U, f ⁻¹' V,
        hUo.preimage hf.continuous, hVo.preimage hf.continuous,
        image_subset_iff.mp hsU, image_subset_iff.mp htV, hUV.preimage f⟩⟩
  refine ⟨fun s hs ↦ ?_⟩
  obtain ⟨F, hFc, rfl⟩ := hf.isClosed_iff.mp hs
  exact hFc.isGδ.preimage hf.continuous

/-- `LongLexicographicRay` is nonempty. -/
theorem nonempty : Nonempty LongLexicographicRay := ⟨⊥⟩

/-- `LongLexicographicRay` is nontrivial. -/
theorem nontrivial : Nontrivial LongLexicographicRay :=
  ⟨⟨_, _, (TopologyByExample.LongLexicographicRay.strictMono_ofOmegaOne (Order.lt_succ ⊥)).ne⟩⟩

/-- `LongLexicographicRay` is linearly orderable. -/
theorem linearlyOrderable :
    ∃ o : LinearOrder LongLexicographicRay, @OrderTopology LongLexicographicRay _ o.toPreorder :=
  ⟨inferInstance, inferInstance⟩

/-- `LongLexicographicRay` is preconnected. -/
theorem preconnectedSpace : PreconnectedSpace LongLexicographicRay := inferInstance

/-- `LongLexicographicRay` is totally path disconnected. -/
theorem totallyPathDisconnectedSpace : TotallyPathDisconnectedSpace LongLexicographicRay :=
  inferInstance

/-- `LongLexicographicRay` is weakly locally compact. -/
theorem weaklyLocallyCompactSpace : WeaklyLocallyCompactSpace LongLexicographicRay :=
  inferInstance

/-- `LongLexicographicRay` is ω-bounded. -/
theorem omegaBounded : ∀ s : Set LongLexicographicRay, s.Countable → IsCompact (closure s) :=
  TopologyByExample.LongLexicographicRay.omegaBounded

/-- `LongLexicographicRay` is not compact, as it contains `ω₁` as a closed subspace. -/
theorem not_compactSpace : ¬CompactSpace LongLexicographicRay := fun _ ↦
  OmegaOne.not_compactSpace
    TopologyByExample.LongLexicographicRay.isClosedEmbedding_ofOmegaOne.compactSpace

/-- `LongLexicographicRay` is not perfectly normal, as it contains `ω₁` as a closed subspace. -/
theorem not_perfectlyNormalSpace : ¬PerfectlyNormalSpace LongLexicographicRay := fun _ ↦
  OmegaOne.not_perfectlyNormalSpace
    (perfectlyNormalSpace_of_isInducing
      TopologyByExample.LongLexicographicRay.isClosedEmbedding_ofOmegaOne.isInducing)

end LongLexicographicRayProfile

/-! ### 2. `KnasterOmegaOnePlusOneBouquet` (ZFC) -/

/-- The Knaster–Kuratowski bouquet over the closed ordinal space `[0, ω₁]`. -/
abbrev KnasterOmegaOnePlusOneBouquet : Type := KnasterDowkerBouquet (OnePoint OmegaOne)

namespace KnasterOmegaOnePlusOneBouquet

/-- `KnasterOmegaOnePlusOneBouquet` is nonempty. -/
theorem nonempty : Nonempty KnasterOmegaOnePlusOneBouquet := inferInstance

/-- `KnasterOmegaOnePlusOneBouquet` is nontrivial. -/
theorem nontrivial : Nontrivial KnasterOmegaOnePlusOneBouquet := inferInstance

/-- `KnasterOmegaOnePlusOneBouquet` is Hausdorff. -/
theorem t2Space : T2Space KnasterOmegaOnePlusOneBouquet := inferInstance

/-- `KnasterOmegaOnePlusOneBouquet` is completely normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace KnasterOmegaOnePlusOneBouquet := by
  let _ : CompletelyNormalSpace (OnePoint OmegaOne) := completelyNormalSpace_onePoint
  exact inferInstance

/-- `KnasterOmegaOnePlusOneBouquet` is not perfectly normal, since `ω₁` embeds into `[0, ω₁]`. -/
theorem not_perfectlyNormalSpace : ¬PerfectlyNormalSpace KnasterOmegaOnePlusOneBouquet :=
  KnasterDowkerBouquet.not_perfectlyNormalSpace_of_not fun _ ↦
    OmegaOne.not_perfectlyNormalSpace
      (LongLexicographicRayProfile.perfectlyNormalSpace_of_isInducing
        OnePoint.isOpenEmbedding_coe.isInducing)

/-- `KnasterOmegaOnePlusOneBouquet` has a dispersion point. -/
theorem hasDispersionPoint : HasDispersionPoint KnasterOmegaOnePlusOneBouquet := by
  have _ : TotallySeparatedSpace (WithTop OmegaOne) := totallySeparatedSpace_of_wellFoundedLT
  have _ : TotallyDisconnectedSpace (WithTop OmegaOne) := inferInstance
  have _ : TotallyDisconnectedSpace (OnePoint OmegaOne) :=
    ⟨fun s _ hs x hx y hy ↦
      OmegaOnePlusOne.homeomorphWithTop.injective
        (TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _)
          (hs.image _ OmegaOnePlusOne.homeomorphWithTop.continuous.continuousOn)
          ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)⟩
  exact inferInstance

/-- `KnasterOmegaOnePlusOneBouquet` is paracompact, as `[0, ω₁]` is compact. -/
theorem paracompactSpace : ParacompactSpace KnasterOmegaOnePlusOneBouquet :=
  CompactParacompactProfiles.knasterDowkerBouquet_paracompactSpace_of_compactSpace

end KnasterOmegaOnePlusOneBouquet

/-! ### 3. `MillerStoneCechNaturals` (under `CH`) -/

namespace S2MillerRefinements

/-- Attachment of the Stone–Čech compactification `βℕ` at an off-seed point of Miller's
biconnected set under `CH`. -/
def MillerStoneCechNaturals (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) : Type :=
  MillerAttach hCH (Ultrafilter ℕ)

namespace MillerStoneCechNaturals

attribute [local instance] StoneCechNaturals.separableSpace

instance instTopologicalSpace (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    TopologicalSpace (MillerStoneCechNaturals hCH) :=
  inferInstanceAs (TopologicalSpace (MillerAttach hCH (Ultrafilter ℕ)))

/-- `MillerStoneCechNaturals` is nonempty. -/
theorem nonempty (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    Nonempty (MillerStoneCechNaturals hCH) :=
  MillerAttach.instNonempty

/-- `MillerStoneCechNaturals` is nontrivial. -/
theorem nontrivial (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    Nontrivial (MillerStoneCechNaturals hCH) :=
  MillerAttach.nontrivial

/-- `MillerStoneCechNaturals` is Hausdorff. -/
theorem t2Space (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    T2Space (MillerStoneCechNaturals hCH) :=
  MillerAttach.t2Space

/-- `MillerStoneCechNaturals` is not completely normal, as `βℕ` embeds as a closed subspace. -/
theorem not_completelyNormalSpace (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ¬CompletelyNormalSpace (MillerStoneCechNaturals hCH) :=
  MillerAttach.not_completelyNormalSpace StoneCechNaturals.not_completelyNormalSpace

/-- `MillerStoneCechNaturals` is biconnected. -/
theorem biconnectedSpace (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    BiconnectedSpace (MillerStoneCechNaturals hCH) :=
  MillerAttach.biconnectedSpace

/-- `MillerStoneCechNaturals` has no dispersion point. -/
theorem not_hasDispersionPoint (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ¬HasDispersionPoint (MillerStoneCechNaturals hCH) :=
  MillerAttach.not_hasDispersionPoint

/-- `MillerStoneCechNaturals` is paracompact, as `βℕ` is compact and separable. -/
theorem paracompactSpace (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ParacompactSpace (MillerStoneCechNaturals hCH) :=
  CompactParacompactProfiles.millerAttach_paracompactSpace_of_compactSpace

end MillerStoneCechNaturals

/-! ### 4. `MillerDiamondSum` (under `◇`) -/

section DiamondSum

open Conj3ScatteredNormalZD OrdinalCombinatorics

/-- Bottom element on `Ω₁` from its well-founded linear order. -/
local instance : OrderBot Ω₁ := WellFoundedLT.toOrderBot Ω₁
/-- Successor order on `Ω₁` from its well-founded linear order. -/
local instance : SuccOrder Ω₁ := SuccOrder.ofLinearWellFoundedLT Ω₁

/-- `SpaceOf D` is not paracompact: it is separable, whereas its open cover
`{belowOf D α | α < ω₁}` has no countable subcover. -/
theorem not_paracompactSpace_spaceOf (D : DiamondData) :
    ¬ParacompactSpace (SpaceOf D) := by
  intro hPara
  let _ : ParacompactSpace (SpaceOf D) := hPara
  let U : Set (Set (SpaceOf D)) := range (belowOf D)
  have hUo : ∀ u ∈ U, IsOpen u := by
    rintro _ ⟨α, rfl⟩
    exact isOpen_belowOf D α
  have hUcov : ⋃₀ U = univ := eq_univ_of_forall fun p ↦
    mem_sUnion.mpr ⟨belowOf D (Order.succ p.level), mem_range_self _, Order.lt_succ p.level⟩
  obtain ⟨V, hVo, hVcov, hVlf, hVref⟩ := paracompactSpace_iff_sets.mp hPara U hUo hUcov
  obtain ⟨E, hEc, hEd⟩ := TopologicalSpace.exists_countable_dense (SpaceOf D)
  let Vne : Set (Set (SpaceOf D)) := {v ∈ V | v.Nonempty}
  have hVne_count : Vne.Countable := by
    have hsub : Vne ⊆ ⋃ e ∈ E, {v ∈ V | e ∈ v} := by
      intro v ⟨hvV, hvne⟩
      obtain ⟨e, hev, heE⟩ := hEd.inter_open_nonempty v (hVo v hvV) hvne
      exact mem_iUnion₂.mpr ⟨e, heE, hvV, hev⟩
    refine (hEc.biUnion fun e _ ↦ ?_).mono hsub
    obtain ⟨t, ht, hfin⟩ := locallyFinite_subtype_iff.mp hVlf e
    refine (hfin.subset ?_).countable
    rintro v ⟨hvV, hev⟩
    exact ⟨hvV, e, hev, mem_of_mem_nhds ht⟩
  have hα (v : Vne) : ∃ α : Ω₁, v.val ⊆ belowOf D α := by
    have hvV : v.val ∈ V := v.property.1
    obtain ⟨u, huU, hvu⟩ := hVref v.val hvV
    obtain ⟨α, rfl⟩ := huU
    exact ⟨α, hvu⟩
  choose αf hαf using hα
  have _ : Countable Vne := hVne_count.to_subtype
  obtain ⟨β, hβ⟩ := exists_bound_of_countable (countable_range αf)
  let p0 : Point := ⟨β, β, 0, le_rfl⟩
  let p : SpaceOf D := p0
  obtain ⟨v, hvV, hpv⟩ := mem_sUnion.mp (hVcov ▸ mem_univ p)
  let v' : Vne := ⟨v, hvV, p, hpv⟩
  have hlt1 : p.level < αf v' := hαf v' hpv
  have hlt2 : αf v' < β := hβ (mem_range_self v')
  exact lt_irrefl β (hlt1.trans hlt2)

/-- Disjoint sum of `OnePoint (SpaceOf D)` and `SpaceOf D`: separable, totally disconnected,
completely normal, countably metacompact, not perfectly normal, and not paracompact. -/
abbrev DiamondSumRemainder (D : DiamondData) : Type :=
  OnePoint (SpaceOf D) ⊕ SpaceOf D

/-- Attachment of `OnePoint (SpaceOf D) ⊕ SpaceOf D` at an off-seed point of Miller's biconnected
set under `◇`. -/
def MillerDiamondSum (hdiam : OrdinalCombinatorics.Diamond) : Type :=
  MillerAttach (Diamond.continuum_hypothesis hdiam)
    (DiamondSumRemainder (Classical.choice (Diamond.exists_diamondData hdiam)))

namespace MillerDiamondSum

private local instance instSeparableSum (D : DiamondData) :
    SeparableSpace (DiamondSumRemainder D) := by
  let _ : SeparableSpace (OnePoint (SpaceOf D)) := DiamondCompact.instSeparableSpaceOnePoint D
  let _ : SeparableSpace (SpaceOf D) := DiamondCompact.instSeparableSpaceSpaceOf D
  exact inferInstance

private local instance instCompletelyNormalSum (D : DiamondData) :
    CompletelyNormalSpace (DiamondSumRemainder D) := by
  let _ : CompletelyNormalSpace (OnePoint (SpaceOf D)) :=
    DiamondCompact.instCompletelyNormalSpaceOnePoint D
  exact inferInstance

private local instance instTotallyDisconnectedSum (D : DiamondData) :
    TotallyDisconnectedSpace (DiamondSumRemainder D) := by
  let _ : TotallyDisconnectedSpace (OnePoint (SpaceOf D)) :=
    DiamondCompact.instTotallyDisconnectedSpaceOnePoint D
  exact totallyDisconnectedSpace_sum_iff.mpr ⟨inferInstance, inferInstance⟩

private local instance instCountablyMetacompactSum (D : DiamondData) :
    CountablyMetacompactSpace (DiamondSumRemainder D) := by
  let _ : CountablyMetacompactSpace (OnePoint (SpaceOf D)) :=
    DiamondCompact.instCountablyMetacompactSpaceOnePoint D
  exact countablyMetacompactSpace_sum_iff.mpr ⟨inferInstance, inferInstance⟩

instance instTopologicalSpace (hdiam : OrdinalCombinatorics.Diamond) :
    TopologicalSpace (MillerDiamondSum hdiam) :=
  inferInstanceAs (TopologicalSpace (MillerAttach _ _))

/-- `MillerDiamondSum` is nonempty. -/
theorem nonempty (hdiam : OrdinalCombinatorics.Diamond) :
    Nonempty (MillerDiamondSum hdiam) :=
  MillerAttach.instNonempty

/-- `MillerDiamondSum` is nontrivial. -/
theorem nontrivial (hdiam : OrdinalCombinatorics.Diamond) :
    Nontrivial (MillerDiamondSum hdiam) :=
  MillerAttach.nontrivial

/-- `MillerDiamondSum` is completely normal. -/
theorem completelyNormalSpace (hdiam : OrdinalCombinatorics.Diamond) :
    CompletelyNormalSpace (MillerDiamondSum hdiam) :=
  MillerAttach.completelyNormalSpace

/-- `MillerDiamondSum` is not perfectly normal, as `OnePoint (SpaceOf D)` embeds as a closed
subspace. -/
theorem not_perfectlyNormalSpace (hdiam : OrdinalCombinatorics.Diamond) :
    ¬PerfectlyNormalSpace (MillerDiamondSum hdiam) :=
  MillerAttach.not_perfectlyNormalSpace fun hPN ↦
    DiamondCompact.not_perfectlyNormalSpaceOnePoint _ (perfectlyNormalSpace_sum_iff.mp hPN).1

/-- `MillerDiamondSum` is biconnected. -/
theorem biconnectedSpace (hdiam : OrdinalCombinatorics.Diamond) :
    BiconnectedSpace (MillerDiamondSum hdiam) :=
  MillerAttach.biconnectedSpace

/-- `MillerDiamondSum` has no dispersion point. -/
theorem not_hasDispersionPoint (hdiam : OrdinalCombinatorics.Diamond) :
    ¬HasDispersionPoint (MillerDiamondSum hdiam) :=
  MillerAttach.not_hasDispersionPoint

/-- `MillerDiamondSum` is countably metacompact. -/
theorem countablyMetacompactSpace (hdiam : OrdinalCombinatorics.Diamond) :
    CountablyMetacompactSpace (MillerDiamondSum hdiam) :=
  MillerAttach.countablyMetacompactSpace

/-- `MillerDiamondSum` is not paracompact, as `SpaceOf D` embeds as a closed subspace. -/
theorem not_paracompactSpace (hdiam : OrdinalCombinatorics.Diamond) :
    ¬ParacompactSpace (MillerDiamondSum hdiam) := fun hPara ↦ by
  let _ : ParacompactSpace (MillerAttach (Diamond.continuum_hypothesis hdiam)
      (DiamondSumRemainder (Classical.choice (Diamond.exists_diamondData hdiam)))) := hPara
  have hemb : IsClosedEmbedding
      (MillerAttach.rem (hCH := Diamond.continuum_hypothesis hdiam)
        (D := DiamondSumRemainder (Classical.choice (Diamond.exists_diamondData hdiam))) ∘
        Sum.inr) :=
    MillerAttach.isClosedEmbedding_rem.comp IsClosedEmbedding.inr
  exact not_paracompactSpace_spaceOf _ hemb.paracompactSpace

end MillerDiamondSum

end DiamondSum

end S2MillerRefinements

end TopologyByExample
