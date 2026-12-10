/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.EMetricSpace.Paracompact
public import LeanPool.TopologyByExample.Spaces.HewittStarDoubledCircle
public import LeanPool.TopologyByExample.Spaces.HewittTelophase
public import LeanPool.TopologyByExample.Spaces.KhalimskyOmegaOne
public import LeanPool.TopologyByExample.Spaces.KnasterOmegaOneBouquet
public import LeanPool.TopologyByExample.Spaces.KnasterTychonoffPlankBouquet
public import LeanPool.TopologyByExample.Spaces.MillerAttachmentSpaces
public import LeanPool.TopologyByExample.Spaces.MillerDiamondCompactAttachment
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.ScatteredOmegaOneInterval
public import LeanPool.TopologyByExample.Spaces.T1NonLocallyConnectedBiconnected
import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions
import LeanPool.TopologyByExample.Theorems.Dowker
import LeanPool.TopologyByExample.Theorems.NormalCountablyMetacompact
import LeanPool.TopologyByExample.Theorems.Paracompactness
import LeanPool.TopologyByExample.Theorems.SeqCompactProduct

/-!
# Compactness and paracompactness profiles for Phase 1C (30-property extension)

This file settles the missing `CompactSpace` and `ParacompactSpace` facts across the catalogue
spaces needed for extending `connectedness-separation-covering` from 28 to 30 properties:

* `TopologyByExample.CompactParacompactProfiles.hewittStarDoubledCircle_not_paracompactSpace`
* `TopologyByExample.CompactParacompactProfiles.hewittTelophase_not_paracompactSpace`
* `TopologyByExample.CompactParacompactProfiles.khalimskyOmegaOne_compactSpace`
* `TopologyByExample.CompactParacompactProfiles.scatteredOmegaOneInterval_not_compactSpace`
* `TopologyByExample.CompactParacompactProfiles.scatteredOmegaOneDoubleTop_not_compactSpace`
* `TopologyByExample.CompactParacompactProfiles.ultrafilterDoubledRationals_not_paracompactSpace`
* `TopologyByExample.CompactParacompactProfiles.millerTwoLimit_not_compactSpace`
* `TopologyByExample.CompactParacompactProfiles.millerTwoLimit_paracompactSpace`
* `TopologyByExample.CompactParacompactProfiles.knasterOmegaOneBouquet_not_paracompactSpace`
* `TopologyByExample.CompactParacompactProfiles.knasterTychonoffPlankBouquet_paracompactSpace`
* `TopologyByExample.CompactParacompactProfiles.millerArensFort_paracompactSpace`
* `TopologyByExample.CompactParacompactProfiles.millerDiamondCompact_paracompactSpace`
* `TopologyByExample.CompactParacompactProfiles.millerFranklinPower_not_paracompactSpace`
* `TopologyByExample.CompactParacompactProfiles.ultrafilterCap_not_paracompactSpace`

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Cardinal

namespace TopologyByExample.CompactParacompactProfiles

/-! ### 1 & 2: Hewitt star condensations are not paracompact -/

/-- `BernsteinNiemytzkiCorkscrew.Space` is not paracompact: it is Hausdorff, so paracompactness
would imply normality and hence separation of its two ideal ends by a continuous real-valued
function. -/
theorem bernsteinNiemytzkiCorkscrew_not_paracompactSpace :
    ¬ParacompactSpace BernsteinNiemytzkiCorkscrew.Space := by
  intro _
  let _ : T2Space BernsteinNiemytzkiCorkscrew.Space := BernsteinNiemytzkiCorkscrew.t2Space
  let _ : NormalSpace BernsteinNiemytzkiCorkscrew.Space :=
    normalSpace_of_paracompactSpace_of_t2Space
  have hne : (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos := by
    intro h; cases h
  obtain ⟨f, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space)))
    (isClosed_singleton (x := (DoubleJones.Space.pos : BernsteinNiemytzkiCorkscrew.Space)))
    (disjoint_singleton.mpr hne)
  have heq := BernsteinNiemytzkiCorkscrew.ideal_values_eq f
  have hf0 : f .neg = 0 := h0 rfl
  have hf1 : f .pos = 1 := h1 rfl
  linarith

/-- Any corkscrew copy whose two ends are attached to distinct points outside that copy embeds
as a closed subspace of `HewittBaseCondensation.Condensed B attach` whenever `B` is `T₁`. -/
theorem hewittBaseCondensation_isClosedEmbedding_copy {B : Type} [TopologicalSpace B] [T1Space B]
    {attach : (B ⊕ ℝ) → HewittBaseCondensation.RawPoint B × HewittBaseCondensation.RawPoint B}
    {i : B ⊕ ℝ}
    (hne : (attach i).1 ≠ (attach i).2)
    (h1 : ∀ k y, (attach i).1 ≠ .cork i k y)
    (h2 : ∀ k y, (attach i).2 ≠ .cork i k y) :
    IsClosedEmbedding (HewittBaseCondensation.copy attach i) := by
  have hinj : Function.Injective (HewittBaseCondensation.copy attach i) := by
    rintro (_ | _ | ⟨k₁, y₁⟩) (_ | _ | ⟨k₂, y₂⟩) h
    · rfl
    · exact (hne (congrArg HewittBaseCondensation.Condensed.toRaw h).symm).elim
    · exact (h2 k₂ y₂ (congrArg HewittBaseCondensation.Condensed.toRaw h)).elim
    · exact (hne (congrArg HewittBaseCondensation.Condensed.toRaw h)).elim
    · rfl
    · exact (h1 k₂ y₂ (congrArg HewittBaseCondensation.Condensed.toRaw h)).elim
    · exact (h2 k₁ y₁ (congrArg HewittBaseCondensation.Condensed.toRaw h).symm).elim
    · exact (h1 k₁ y₁ (congrArg HewittBaseCondensation.Condensed.toRaw h).symm).elim
    · have hraw := congrArg HewittBaseCondensation.Condensed.toRaw h
      cases hraw
      rfl
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap
    (HewittBaseCondensation.continuous_copy i) hinj fun F hF ↦ ?_
  refine HewittBaseCondensation.isClosed_iff.mpr ⟨?_, fun j ↦ ?_⟩
  · apply Set.Finite.isClosed
    have hfin : ({⟨(attach i).1⟩, ⟨(attach i).2⟩} :
        Set (HewittBaseCondensation.Condensed B attach)).Finite := by simp
    refine (hfin.preimage HewittBaseCondensation.base_injective.injOn).subset ?_
    rintro b ⟨w, -, hw⟩
    cases w with
    | neg => exact Or.inr hw.symm
    | pos => exact Or.inl hw.symm
    | point k y => cases hw
  · by_cases hji : j = i
    · subst hji
      rwa [hinj.preimage_image]
    · apply Set.Finite.isClosed
      let S : Set BernsteinNiemytzkiCorkscrew.Space :=
        {DoubleJones.Space.neg, .pos} ∪
        {w | HewittBaseCondensation.copy attach j w ∈
          ({⟨(attach i).1⟩, ⟨(attach i).2⟩} : Set (HewittBaseCondensation.Condensed B attach))}
      have hSfin : S.Finite := by
        refine (show ({DoubleJones.Space.neg, .pos} :
            Set BernsteinNiemytzkiCorkscrew.Space).Finite by simp).union ?_
        have hsub : {w | HewittBaseCondensation.copy attach j w ∈
            ({⟨(attach i).1⟩, ⟨(attach i).2⟩} : Set (HewittBaseCondensation.Condensed B attach))} ⊆
            {DoubleJones.Space.neg, .pos} ∪
            (fun p : ℤ × Niemytzki ↦ DoubleJones.Space.point p.1 p.2) ''
              {p : ℤ × Niemytzki | HewittBaseCondensation.RawPoint.cork j p.1 p.2 = (attach i).1 ∨
                HewittBaseCondensation.RawPoint.cork j p.1 p.2 = (attach i).2} := by
          rintro (_ | _ | ⟨k, y⟩) hw
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr rfl)
          · refine Or.inr ⟨(k, y), ?_, rfl⟩
            rcases hw with hw | hw
            · exact Or.inl (congrArg HewittBaseCondensation.Condensed.toRaw hw)
            · exact Or.inr (congrArg HewittBaseCondensation.Condensed.toRaw hw)
        refine ((show ({DoubleJones.Space.neg, .pos} :
            Set BernsteinNiemytzkiCorkscrew.Space).Finite by simp).union ?_).subset hsub
        have hpinj : Function.Injective (fun p : ℤ × Niemytzki ↦
            HewittBaseCondensation.RawPoint.cork (B := B) j p.1 p.2) := by
          rintro ⟨k₁, y₁⟩ ⟨k₂, y₂⟩ h
          cases h
          rfl
        have hfin2 : ({(attach i).1, (attach i).2} :
            Set (HewittBaseCondensation.RawPoint B)).Finite := by simp
        exact (hfin2.preimage hpinj.injOn).image _
      refine hSfin.subset ?_
      rintro (_ | _ | ⟨k, y⟩) ⟨w, -, hw⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · cases w with
        | neg => exact Or.inr (Or.inr hw.symm)
        | pos => exact Or.inr (Or.inl hw.symm)
        | point k' y' =>
          have hraw := congrArg HewittBaseCondensation.Condensed.toRaw hw
          cases hraw
          exact (hji rfl).elim

/-- The Hewitt star condensation over the doubled-sequence circle is not paracompact. -/
theorem hewittStarDoubledCircle_not_paracompactSpace :
    ¬ParacompactSpace HewittStarDoubledCircle := by
  intro _
  have h1ne : (1 : Circle) ≠ -1 := by
    intro h
    have hc := congrArg (fun z : Circle ↦ (z : ℂ).re) h
    norm_num at hc
  let x₀ : HewittStarDoubledCircle.NonAnchor :=
    ⟨.base (.pt 1), fun h ↦
      h1ne (CircleDoubledSequence.pt.inj (HewittBaseCondensation.RawPoint.base.inj h))⟩
  let i₀ : CircleDoubledSequence ⊕ ℝ := HewittStarDoubledCircle.starEnum.symm (0, x₀)
  have h1 : (HewittStarDoubledCircle.starAttach i₀).1 = .base (.pt 1) := by
    simp [HewittStarDoubledCircle.starAttach, i₀, x₀]
  have h2 : (HewittStarDoubledCircle.starAttach i₀).2 = .base (.pt (-1)) := rfl
  have hemb : IsClosedEmbedding
      (HewittBaseCondensation.copy HewittStarDoubledCircle.starAttach i₀) := by
    apply hewittBaseCondensation_isClosedEmbedding_copy
    · rw [h1, h2]
      exact fun h ↦ h1ne (CircleDoubledSequence.pt.inj (HewittBaseCondensation.RawPoint.base.inj h))
    · rw [h1]; intro k y h; cases h
    · rw [h2]; intro k y h; cases h
  exact bernsteinNiemytzkiCorkscrew_not_paracompactSpace hemb.paracompactSpace

/-- The Hewitt star condensation over the telophase space is not paracompact. -/
theorem hewittTelophase_not_paracompactSpace :
    ¬ParacompactSpace HewittTelophase := by
  intro _
  let halfPt : Ioc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hhalf_ne : halfPt ≠ TelophaseBase.onePt := by
    intro h
    have hv := congrArg Subtype.val h
    norm_num [halfPt, TelophaseBase.onePt] at hv
  let x₀ : HewittTelophase.Attachable :=
    ⟨.base (.pos halfPt),
      ⟨(fun h ↦ by cases h), (fun h ↦ by cases h),
        fun h ↦ hhalf_ne (TelophaseBase.pos.inj (HewittBaseCondensation.RawPoint.base.inj h))⟩⟩
  let i₀ : TelophaseBase ⊕ ℝ := HewittTelophase.starEnum.symm x₀
  have h1 : (HewittTelophase.starAttach i₀).1 = .base (.pos halfPt) := by
    simp [HewittTelophase.starAttach, i₀, x₀]
  have h2 : (HewittTelophase.starAttach i₀).2 = .base (.pos TelophaseBase.onePt) := rfl
  have hemb : IsClosedEmbedding
      (HewittBaseCondensation.copy HewittTelophase.starAttach i₀) := by
    apply hewittBaseCondensation_isClosedEmbedding_copy
    · rw [h1, h2]
      exact fun h ↦ hhalf_ne (TelophaseBase.pos.inj (HewittBaseCondensation.RawPoint.base.inj h))
    · rw [h1]; intro k y h; cases h
    · rw [h2]; intro k y h; cases h
  exact bernsteinNiemytzkiCorkscrew_not_paracompactSpace hemb.paracompactSpace

/-! ### 3: The Khalimsky topology on `ω₁ + 1` is compact -/

/-- The identity map from `ω₁ + 1` with the order topology to `KhalimskyOmegaOne` is continuous. -/
theorem continuous_khalimskyOmegaOne_mk :
    Continuous (KhalimskyOmegaOne.mk : WithTop OmegaOne → KhalimskyOmegaOne) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  intro x hx
  cases x with
  | top =>
    obtain ⟨β, hβ⟩ := hU.1 hx
    refine mem_of_superset (isOpen_Ioi.mem_nhds (WithTop.coe_lt_top β)) ?_
    intro y hy
    cases y with
    | top => exact hx
    | coe γ => exact hβ γ (WithTop.coe_lt_coe.mp hy)
  | coe α =>
    rcases KhalimskyOmegaOne.ord_cases α with rfl | ⟨β, rfl⟩ | hlim
    · have hlt : ((⊥ : OmegaOne) : WithTop OmegaOne) <
          ((Order.succ ⊥ : OmegaOne) : WithTop OmegaOne) :=
        WithTop.coe_lt_coe.mpr (Order.lt_succ ⊥)
      refine mem_of_superset (isOpen_Iio.mem_nhds hlt) ?_
      intro y hy
      cases y with
      | top => exact (not_lt_of_ge le_top (mem_Iio.mp hy)).elim
      | coe γ =>
        have hγle : γ ≤ ⊥ := Order.le_of_lt_succ (WithTop.coe_lt_coe.mp hy)
        have hγ : γ = ⊥ := le_antisymm hγle bot_le
        simpa [hγ] using hx
    · have hmem : ((Order.succ β : OmegaOne) : WithTop OmegaOne) ∈
          Ioo (β : WithTop OmegaOne) ((Order.succ (Order.succ β) : OmegaOne) : WithTop OmegaOne) :=
        ⟨WithTop.coe_lt_coe.mpr (Order.lt_succ β),
         WithTop.coe_lt_coe.mpr (Order.lt_succ (Order.succ β))⟩
      refine mem_of_superset (isOpen_Ioo.mem_nhds hmem) ?_
      intro y hy
      cases y with
      | top => exact (not_lt_of_ge le_top hy.2).elim
      | coe γ =>
        have h1 : Order.succ β ≤ γ := Order.succ_le_of_lt (WithTop.coe_lt_coe.mp hy.1)
        have h2 : γ ≤ Order.succ β := Order.le_of_lt_succ (WithTop.coe_lt_coe.mp hy.2)
        have hγ : γ = Order.succ β := le_antisymm h2 h1
        simpa [hγ] using hx
    · have heven : ¬KhalimskyOmegaOne.isOdd α := KhalimskyOmegaOne.not_isOdd_of_isSuccLimit hlim
      obtain ⟨β, hβα, hβ⟩ := (hU.2 α hx heven).2.2 hlim
      have hmem : (α : WithTop OmegaOne) ∈
          Ioo (β : WithTop OmegaOne) ((Order.succ α : OmegaOne) : WithTop OmegaOne) :=
        ⟨WithTop.coe_lt_coe.mpr hβα, WithTop.coe_lt_coe.mpr (Order.lt_succ α)⟩
      refine mem_of_superset (isOpen_Ioo.mem_nhds hmem) ?_
      intro y hy
      cases y with
      | top => exact (not_lt_of_ge le_top hy.2).elim
      | coe γ =>
        have h1 : β < γ := WithTop.coe_lt_coe.mp hy.1
        have h2 : γ ≤ α := Order.le_of_lt_succ (WithTop.coe_lt_coe.mp hy.2)
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact hx
        · exact hβ γ h1 hlt

/-- The Khalimsky topology on `ω₁ + 1` is compact, being a continuous image of `ω₁ + 1` with the
order topology. -/
theorem khalimskyOmegaOne_compactSpace : CompactSpace KhalimskyOmegaOne := by
  have _ : CompactSpace (WithTop OmegaOne) := (onePointHomeomorphWithTop OmegaOne).compactSpace
  have hsurj : Function.Surjective (KhalimskyOmegaOne.mk : WithTop OmegaOne → KhalimskyOmegaOne) :=
    fun ⟨x⟩ ↦ ⟨x, rfl⟩
  rw [← isCompact_univ_iff, ← hsurj.range_eq, ← image_univ]
  exact isCompact_univ.image continuous_khalimskyOmegaOne_mk

/-! ### 4 & 5: Scattered products of `[0, 1]` and `ω₁` are not compact -/

/-- For each `α : OmegaOne`, the strict initial-level set `{p | p.level < α}` is open in
`ScatteredOmegaOneInterval`. -/
private theorem isOpen_level_lt (α : OmegaOne) :
    IsOpen ({p : ScatteredOmegaOneInterval | p.level < α}) :=
  ⟨fun _ _ _ h hβα ↦ hβα.trans h,
   fun t _ h _ ↦ ⟨univ, isOpen_univ, mem_univ t, fun _ _ _ hβα ↦ hβα.trans h⟩⟩

/-- `ScatteredOmegaOneInterval` is not compact: the open sets `{p | p.level < α}` cover the space
with no finite subcover. -/
theorem scatteredOmegaOneInterval_not_compactSpace :
    ¬CompactSpace ScatteredOmegaOneInterval := by
  intro _
  let U : OmegaOne → Set ScatteredOmegaOneInterval := fun α ↦ {p | p.level < α}
  have hcov : (univ : Set ScatteredOmegaOneInterval) ⊆ ⋃ α : OmegaOne, U α := fun p _ ↦
    mem_iUnion.mpr ⟨Order.succ p.level, Order.lt_succ p.level⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U isOpen_level_lt hcov
  obtain ⟨α₀, hα₀⟩ := OmegaOne.bddAbove_of_countable s.countable_toSet
  obtain ⟨α, hαs, hlt⟩ := mem_iUnion₂.mp (hs (mem_univ ⟨0, Order.succ α₀⟩))
  exact not_lt_of_ge (hα₀ hαs) ((Order.lt_succ α₀).trans hlt)

/-- `ScatteredOmegaOneDoubleTop` is not compact: the open set `{x | proj x < 1 / 2}` together with
`base '' {p | p.level < α}` (`α : OmegaOne`) covers the space with no finite subcover. -/
theorem scatteredOmegaOneDoubleTop_not_compactSpace :
    ¬CompactSpace ScatteredOmegaOneDoubleTop := by
  intro _
  let Utop : Set ScatteredOmegaOneDoubleTop :=
    {x | ((ScatteredOmegaOneDoubleTop.proj x : unitInterval) : ℝ) < 1 / 2}
  have hUtop : IsOpen Utop :=
    (isOpen_Iio.preimage continuous_subtype_val).preimage ScatteredOmegaOneDoubleTop.continuous_proj
  let Uord : OmegaOne → Set ScatteredOmegaOneDoubleTop :=
    fun α ↦ ScatteredOmegaOneDoubleTop.base '' {p | p.level < α}
  have hUord (α : OmegaOne) : IsOpen (Uord α) := by
    refine ⟨?_, fun b ⟨_, _, h⟩ ↦ by cases h⟩
    rw [preimage_image_eq _ ScatteredOmegaOneDoubleTop.base_injective]
    exact isOpen_level_lt α
  let U : Option OmegaOne → Set ScatteredOmegaOneDoubleTop
    | none => Utop
    | some α => Uord α
  have hUo : ∀ i, IsOpen (U i)
    | none => hUtop
    | some α => hUord α
  have hcov : (univ : Set ScatteredOmegaOneDoubleTop) ⊆ ⋃ i : Option OmegaOne, U i := by
    intro x _
    cases x with
    | top b =>
      refine mem_iUnion.mpr ⟨none, ?_⟩
      change ((0 : unitInterval) : ℝ) < 1 / 2
      norm_num
    | base p =>
      exact mem_iUnion.mpr ⟨some (Order.succ p.level), ⟨p, Order.lt_succ p.level, rfl⟩⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUo hcov
  let A : Set OmegaOne := {α | some α ∈ s}
  have hAc : A.Countable := s.countable_toSet.preimage (Option.some_injective OmegaOne)
  obtain ⟨α₀, hα₀⟩ := OmegaOne.bddAbove_of_countable hAc
  obtain ⟨i, his, hi⟩ := mem_iUnion₂.mp
    (hs (mem_univ (ScatteredOmegaOneDoubleTop.base ⟨1, Order.succ α₀⟩)))
  cases i with
  | none =>
    change ((1 : unitInterval) : ℝ) < 1 / 2 at hi
    norm_num at hi
  | some α =>
    obtain ⟨p, hp, hpeq⟩ := hi
    have hp1 := ScatteredOmegaOneDoubleTop.base_injective hpeq
    rw [hp1] at hp
    exact not_lt_of_ge (hα₀ his) ((Order.lt_succ α₀).trans hp)

/-! ### 6: `UltrafilterDoubledRationals` is not paracompact -/

/-- `UltrafilterDoubledRationals` is not paracompact: the open cover removing all duplicate points
except one has no locally finite open refinement because every open set containing a duplicate
point meets `range nat` in a member of `hyperfilter ℕ`. -/
theorem ultrafilterDoubledRationals_not_paracompactSpace :
    ¬ParacompactSpace T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals := by
  intro _
  let U : ℚ → Set T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals :=
    fun q ↦ {x | match x with
      | .nat _ => True
      | .base _ => True
      | .dup u => u = q}
  have hUo (q : ℚ) : IsOpen (U q) :=
    T1NonLocallyConnectedBiconnected.UltrafilterDoubleSpace.isOpen_iff.mpr
      ⟨Or.inl univ_mem, isOpen_univ, fun u _ ↦
        ⟨univ_mem, Set.univ, isOpen_univ, trivial, fun _ _ ↦ trivial⟩⟩
  have hcov : (⋃ q : ℚ, U q) = univ := eq_univ_of_forall fun x ↦ by
    cases x with
    | nat _ => exact mem_iUnion.mpr ⟨0, trivial⟩
    | base _ => exact mem_iUnion.mpr ⟨0, trivial⟩
    | dup q => exact mem_iUnion.mpr ⟨q, rfl⟩
  obtain ⟨V, hVo, hVcov, hVlf, hVU⟩ := precise_refinement U hUo hcov
  have hdup (q : ℚ) :
      T1NonLocallyConnectedBiconnected.UltrafilterDoubleSpace.dup q ∈ V q := by
    obtain ⟨r, hr⟩ := mem_iUnion.mp (hVcov.symm ▸ mem_univ
      (T1NonLocallyConnectedBiconnected.UltrafilterDoubleSpace.dup q))
    have hqr : q = r := hVU r hr
    simpa [hqr] using hr
  obtain ⟨N, hN, hNfin⟩ := hVlf (.nat 0)
  obtain ⟨O, hON, hOo, h0O⟩ := mem_nhds_iff.mp hN
  have hOf : (T1NonLocallyConnectedBiconnected.UltrafilterDoubleSpace.nat (U := ℚ) ⁻¹' O) ∈
      (hyperfilter ℕ : Filter ℕ) :=
    T1NonLocallyConnectedBiconnected.UltrafilterDoubleSpace.nat_preimage_mem_of_isOpen hOo h0O
  have hall : {q : ℚ | (V q ∩ N).Nonempty} = univ := by
    apply eq_univ_of_forall
    intro q
    have hVf : (T1NonLocallyConnectedBiconnected.UltrafilterDoubleSpace.nat (U := ℚ) ⁻¹' V q) ∈
        (hyperfilter ℕ : Filter ℕ) :=
      ((T1NonLocallyConnectedBiconnected.UltrafilterDoubleSpace.isOpen_iff.mp
        (hVo q)).2.2 q (hdup q)).1
    obtain ⟨m, hmV, hmO⟩ := (hyperfilter ℕ).nonempty_of_mem (inter_mem hVf hOf)
    exact ⟨.nat m, hmV, hON hmO⟩
  rw [hall] at hNfin
  exact Set.infinite_univ hNfin

/-! ### 8 & 9: Knaster–Kuratowski bouquets -/

/-- The Knaster–Kuratowski bouquet over `ω₁` is not paracompact, since `ω₁` embeds as a closed
subspace and is countably compact but not compact. -/
theorem knasterOmegaOneBouquet_not_paracompactSpace :
    ¬ParacompactSpace KnasterOmegaOneBouquet := by
  intro _
  let _ : ParacompactSpace OmegaOne := KnasterDowkerBouquet.isClosedEmbedding_base.paracompactSpace
  exact OmegaOne.not_compactSpace compactSpace_of_paracompactSpace_of_countablyCompactSpace

/-- The Knaster–Kuratowski bouquet over any compact space `D` is paracompact. -/
theorem knasterDowkerBouquet_paracompactSpace_of_compactSpace {D : Type*} [TopologicalSpace D]
    [CompactSpace D] : ParacompactSpace (KnasterDowkerBouquet D) := by
  classical
  refine paracompactSpace_iff_sets.mpr fun U hUo hU ↦ ?_
  obtain ⟨Uapex, hUapex_mem, hapex⟩ := mem_sUnion.mp (hU ▸ mem_univ (KnasterDowkerBouquet.apex :
    KnasterDowkerBouquet D))
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := (hUo Uapex hUapex_mem).1 hapex
  let r : ℝ := min r₀ (KnasterDowkerBouquet.d0 / 3)
  have hr_pos : 0 < r := lt_min hr₀_pos (by linarith [KnasterDowkerBouquet.d0_pos])
  have hr_sub : KnasterDowkerBouquet.apexBall (D := D) r ⊆ Uapex := fun x hx ↦ by
    cases x with
    | apex => exact hapex
    | base _ => exact False.elim hx
    | petal d z => exact hr₀_sub d z (lt_of_lt_of_le hx (min_le_left _ _))
  rcases isEmpty_or_nonempty D with hE | hNE
  · refine ⟨{KnasterDowkerBouquet.apexBall r}, ?_, ?_, locallyFinite_of_finite _, ?_⟩
    · rintro _ rfl
      exact KnasterDowkerBouquet.isOpen_apexBall hr_pos
    · apply eq_univ_of_forall
      intro x
      cases x with
      | apex => exact mem_sUnion.mpr ⟨_, rfl, trivial⟩
      | base d => exact isEmptyElim d
      | petal d _ => exact isEmptyElim d
    · rintro _ rfl
      exact ⟨Uapex, hUapex_mem, hr_sub⟩
  · have hbase (d : D) : ∃ (u : Set (KnasterDowkerBouquet D)) (V : Set D) (ε : ℝ),
        u ∈ U ∧ IsOpen V ∧ d ∈ V ∧ 0 < ε ∧ KnasterDowkerBouquet.baseNbhd V ε ⊆ u := by
      obtain ⟨u, huU, hdu⟩ := mem_sUnion.mp (hU ▸ mem_univ (KnasterDowkerBouquet.base d))
      obtain ⟨V, hVo, hdV, ε, hε, hVsub, hPsub⟩ := (hUo u huU).2.1 d hdu
      refine ⟨u, V, ε, huU, hVo, hdV, hε, fun x hx ↦ ?_⟩
      cases x with
      | apex => exact False.elim hx
      | base d' => exact hVsub d' hx
      | petal d' z => exact hPsub d' hx.1 z hx.2
    choose Ubase Vbase εbase hUbase_mem hVbase_o hdVbase hεbase_pos hbase_sub using hbase
    have hDcov : (univ : Set D) ⊆ ⋃ d : D, Vbase d := fun d _ ↦
      mem_iUnion.mpr ⟨d, hdVbase d⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover Vbase hVbase_o hDcov
    have hsne : s.Nonempty := by
      obtain ⟨d₀⟩ := hNE
      obtain ⟨d, hds, -⟩ := mem_iUnion₂.mp (hs (mem_univ d₀))
      exact ⟨d, hds⟩
    let ε : ℝ := s.inf' hsne εbase
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff hsne).mpr fun d _ ↦ hεbase_pos d
    have hε_le : ∀ d ∈ s, ε ≤ εbase d := fun d hd ↦ Finset.inf'_le εbase hd
    let F : Set KnasterDowkerBouquet.KInner :=
      {z | r ≤ dist z.val KnasterDowkerBouquet.kApex ∧
           ε ≤ dist z.val KnasterDowkerBouquet.kBase}
    have hFc : IsClosed F :=
      (isClosed_le continuous_const (continuous_subtype_val.dist continuous_const)).inter
        (isClosed_le continuous_const (continuous_subtype_val.dist continuous_const))
    let G : Set KnasterDowkerBouquet.KInner :=
      {z | r / 2 < dist z.val KnasterDowkerBouquet.kApex ∧
           ε / 2 < dist z.val KnasterDowkerBouquet.kBase}
    have hGo : IsOpen G :=
      (isOpen_lt continuous_const (continuous_subtype_val.dist continuous_const)).inter
        (isOpen_lt continuous_const (continuous_subtype_val.dist continuous_const))
    have hFG : F ⊆ G := fun z hz ↦ ⟨by linarith [hz.1, hr_pos], by linarith [hz.2, hε_pos]⟩
    have hKpara : ParacompactSpace KnasterDowkerBouquet.KInner := inferInstance
    have href (d : D) : ∃ W : Set (Set KnasterDowkerBouquet.KInner),
        (∀ w ∈ W, IsOpen w) ∧
        (∀ z ∈ F, ∃ w ∈ W, z ∈ w) ∧
        LocallyFinite (fun w : W ↦ (w : Set KnasterDowkerBouquet.KInner)) ∧
        (∀ w ∈ W, w ⊆ G ∧ ∃ u ∈ U, KnasterDowkerBouquet.petal d '' w ⊆ u) := by
      let Cd : Set (Set KnasterDowkerBouquet.KInner) :=
        insert Fᶜ ((fun u ↦ KnasterDowkerBouquet.petal d ⁻¹' u ∩ G) '' U)
      have hCdo : ∀ c ∈ Cd, IsOpen c := by
        rintro c (rfl | ⟨u, huU, rfl⟩)
        · exact hFc.isOpen_compl
        · exact ((hUo u huU).preimage (KnasterDowkerBouquet.continuous_petal d)).inter hGo
      have hCdcov : ⋃₀ Cd = univ := eq_univ_of_forall fun z ↦ by
        by_cases hzF : z ∈ F
        · obtain ⟨u, huU, hzu⟩ := mem_sUnion.mp (hU ▸ mem_univ (KnasterDowkerBouquet.petal d z))
          exact mem_sUnion.mpr ⟨_, Or.inr ⟨u, huU, rfl⟩, hzu, hFG hzF⟩
        · exact mem_sUnion.mpr ⟨Fᶜ, Or.inl rfl, hzF⟩
      obtain ⟨R, hRo, hRcov, hRlf, hRref⟩ := paracompactSpace_iff_sets.mp hKpara Cd hCdo hCdcov
      let W : Set (Set KnasterDowkerBouquet.KInner) :=
        {w ∈ R | w ⊆ G ∧ ∃ u ∈ U, KnasterDowkerBouquet.petal d '' w ⊆ u}
      refine ⟨W, fun w hw ↦ hRo w hw.1, ?_, ?_, fun w hw ↦ hw.2⟩
      · intro z hzF
        obtain ⟨w, hwR, hzw⟩ := mem_sUnion.mp (hRcov ▸ mem_univ z)
        obtain ⟨c, hcCd, hwc⟩ := hRref w hwR
        rcases hcCd with rfl | ⟨u, huU, rfl⟩
        · exact (hwc hzw hzF).elim
        · refine ⟨w, ⟨hwR, fun y hy ↦ (hwc hy).2, u, huU, ?_⟩, hzw⟩
          rintro _ ⟨y, hy, rfl⟩
          exact (hwc hy).1
      · rw [locallyFinite_subtype_iff] at hRlf ⊢
        intro z
        obtain ⟨t, ht, hfin⟩ := hRlf z
        exact ⟨t, ht, hfin.subset fun w ⟨hwW, hwt⟩ ↦ ⟨hwW.1, hwt⟩⟩
    choose Wd hWdo hWdcov hWdlfin hWdsub using href
    let V0 : Set (Set (KnasterDowkerBouquet D)) := {KnasterDowkerBouquet.apexBall r}
    let V1 : Set (Set (KnasterDowkerBouquet D)) :=
      (fun d ↦ KnasterDowkerBouquet.baseNbhd (Vbase d) (εbase d)) '' (s : Set D)
    let V2 : Set (Set (KnasterDowkerBouquet D)) :=
      ⋃ d : D, (fun w ↦ KnasterDowkerBouquet.petal d '' w) '' Wd d
    refine ⟨V0 ∪ V1 ∪ V2, ?_, ?_, ?_, ?_⟩
    · rintro v ((rfl | ⟨d, -, rfl⟩) | hv)
      · exact KnasterDowkerBouquet.isOpen_apexBall hr_pos
      · exact KnasterDowkerBouquet.isOpen_baseNbhd (hVbase_o d) (hεbase_pos d)
      · obtain ⟨d, w, hw, rfl⟩ := by simpa [V2] using hv
        exact (KnasterDowkerBouquet.isOpenEmbedding_petal d).isOpenMap w (hWdo d w hw)
    · apply eq_univ_of_forall
      intro x
      cases x with
      | apex => exact mem_sUnion.mpr ⟨_, Or.inl (Or.inl rfl), trivial⟩
      | base d =>
        obtain ⟨d', hd's, hdV⟩ := mem_iUnion₂.mp (hs (mem_univ d))
        exact mem_sUnion.mpr ⟨_, Or.inl (Or.inr ⟨d', hd's, rfl⟩), hdV⟩
      | petal d z =>
        by_cases hr_lt : dist z.val KnasterDowkerBouquet.kApex < r
        · exact mem_sUnion.mpr ⟨_, Or.inl (Or.inl rfl), hr_lt⟩
        · by_cases hε_lt : dist z.val KnasterDowkerBouquet.kBase < ε
          · obtain ⟨d', hd's, hdV⟩ := mem_iUnion₂.mp (hs (mem_univ d))
            exact mem_sUnion.mpr ⟨_, Or.inl (Or.inr ⟨d', hd's, rfl⟩),
              hdV, lt_of_lt_of_le hε_lt (hε_le d' hd's)⟩
          · obtain ⟨w, hwW, hzw⟩ := hWdcov d z ⟨not_lt.mp hr_lt, not_lt.mp hε_lt⟩
            exact mem_sUnion.mpr ⟨_, Or.inr (mem_iUnion.mpr ⟨d, ⟨w, hwW, rfl⟩⟩), ⟨z, hzw, rfl⟩⟩
    · rw [locallyFinite_subtype_iff]
      intro x
      have h01fin : (V0 ∪ V1).Finite :=
        (finite_singleton _).union (s.finite_toSet.image _)
      have hV2lf : ∃ t ∈ 𝓝 x, {v ∈ V2 | (v ∩ t).Nonempty}.Finite := by
        cases x with
        | apex =>
          refine ⟨KnasterDowkerBouquet.apexBall (r / 2),
            (KnasterDowkerBouquet.isOpen_apexBall (half_pos hr_pos)).mem_nhds trivial, ?_⟩
          have hemp : {v ∈ V2 | (v ∩ KnasterDowkerBouquet.apexBall (r / 2)).Nonempty} = ∅ := by
            ext v
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
            rintro hv ⟨y, hy1, hy2⟩
            obtain ⟨d, w, hw, rfl⟩ := by simpa [V2] using hv
            obtain ⟨z, hzw, rfl⟩ := hy1
            exact not_lt_of_ge (le_of_lt ((hWdsub d w hw).1 hzw).1) hy2
          rw [hemp]
          exact finite_empty
        | base d₀ =>
          refine ⟨KnasterDowkerBouquet.baseNbhd univ (ε / 2),
            (KnasterDowkerBouquet.isOpen_baseNbhd isOpen_univ (half_pos hε_pos)).mem_nhds trivial,
            ?_⟩
          have hemp :
              {v ∈ V2 | (v ∩ KnasterDowkerBouquet.baseNbhd univ (ε / 2)).Nonempty} = ∅ := by
            ext v
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
            rintro hv ⟨y, hy1, hy2⟩
            obtain ⟨d, w, hw, rfl⟩ := by simpa [V2] using hv
            obtain ⟨z, hzw, rfl⟩ := hy1
            exact not_lt_of_ge (le_of_lt ((hWdsub d w hw).1 hzw).2) hy2.2
          rw [hemp]
          exact finite_empty
        | petal d₀ z₀ =>
          obtain ⟨t, ht, hfin⟩ := locallyFinite_subtype_iff.mp (hWdlfin d₀) z₀
          obtain ⟨O, hOt, hOo, hz₀O⟩ := mem_nhds_iff.mp ht
          refine ⟨KnasterDowkerBouquet.petal d₀ '' O,
            ((KnasterDowkerBouquet.isOpenEmbedding_petal d₀).isOpenMap O hOo).mem_nhds
              ⟨z₀, hz₀O, rfl⟩, ?_⟩
          have hsub : {v ∈ V2 | (v ∩ KnasterDowkerBouquet.petal d₀ '' O).Nonempty} ⊆
              (fun w ↦ KnasterDowkerBouquet.petal d₀ '' w) ''
                {w ∈ Wd d₀ | (w ∩ t).Nonempty} := by
            rintro v ⟨hv, ⟨y, hy1, ⟨z, hzO, rfl⟩⟩⟩
            obtain ⟨d, w, hw, rfl⟩ := by simpa [V2] using hv
            obtain ⟨z', hz'w, heq⟩ := hy1
            cases heq
            exact ⟨w, ⟨hw, ⟨z, hz'w, hOt hzO⟩⟩, rfl⟩
          exact (hfin.image _).subset hsub
      obtain ⟨t, ht, hV2fin⟩ := hV2lf
      refine ⟨t, ht, (h01fin.union hV2fin).subset ?_⟩
      rintro v ⟨(h01 | hv2), hne⟩
      · exact Or.inl h01
      · exact Or.inr ⟨hv2, hne⟩
    · rintro v ((rfl | ⟨d, -, rfl⟩) | hv)
      · exact ⟨Uapex, hUapex_mem, hr_sub⟩
      · exact ⟨Ubase d, hUbase_mem d, hbase_sub d⟩
      · obtain ⟨d, w, hw, rfl⟩ := by simpa [V2] using hv
        exact (hWdsub d w hw).2

/-- The Knaster–Kuratowski bouquet over the Tychonoff plank is paracompact. -/
theorem knasterTychonoffPlankBouquet_paracompactSpace :
    ParacompactSpace KnasterTychonoffPlankBouquet :=
  knasterDowkerBouquet_paracompactSpace_of_compactSpace

/-! ### 7, 10, 11, 12: Miller attachment spaces -/

/-- For any nonempty separable `D`, `MillerAttach hCH D` is not compact: its canonical projection
onto `MillerBiconnectedSet` is continuous and surjective, while `MillerBiconnectedSet` is a
nontrivial Hausdorff biconnected space and hence not compact. -/
theorem millerAttach_not_compactSpace {hCH : Cardinal.continuum.{0} = Cardinal.aleph 1} {D : Type*}
    [TopologicalSpace D] [SeparableSpace D] [Nonempty D] :
    ¬CompactSpace (S2MillerRefinements.MillerAttach hCH D) := by
  intro _
  have hsurj :
      Function.Surjective (S2MillerRefinements.MillerAttach.proj (hCH := hCH) (D := D)) := by
    intro m
    by_cases hm : m = S2MillerRefinements.millerOffSeedPoint hCH
    · exact ⟨.rem (Classical.arbitrary D), hm.symm⟩
    · exact ⟨.old ⟨m, hm⟩, rfl⟩
  have _ : CompactSpace MillerBiconnectedSet := by
    rw [← isCompact_univ_iff, ← hsurj.range_eq, ← image_univ]
    exact isCompact_univ.image S2MillerRefinements.MillerAttach.continuous_proj
  let _ : BiconnectedSpace MillerBiconnectedSet := MillerBiconnectedSet.biconnectedSpace hCH
  have _ : Subsingleton MillerBiconnectedSet :=
    subsingleton_of_compactSpace_of_t2Space_of_biconnectedSpace
  have hnt : Nontrivial MillerBiconnectedSet :=
    ⟨⟨(S2MillerRefinements.MillerAttach.ann hCH).center 0,
      S2MillerRefinements.millerOffSeedPoint hCH,
      (S2MillerRefinements.MillerAttach.ann hCH).center_ne_base 0⟩⟩
  exact not_subsingleton_iff_nontrivial.mpr hnt inferInstance

/-- `MillerTwoLimit` is not compact. -/
theorem millerTwoLimit_not_compactSpace (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ¬CompactSpace (T1NonLocallyConnectedBiconnected.MillerTwoLimit hCH) := by
  let _ : Nonempty TwoLimitSequence := ⟨.nat 0⟩
  exact millerAttach_not_compactSpace

/-- Shrinking the ambient radius and slot-ball scale of a full collar puts its closure inside
the original full collar. -/
private theorem closure_collar_univ_subset {hCH : Cardinal.continuum.{0} = Cardinal.aleph 1}
    {D : Type*} [TopologicalSpace D] [SeparableSpace D] {ε s : ℝ}
    (hε : 0 < ε) (hs : 0 < s) (hsle : s ≤ 1) :
    closure (S2MillerRefinements.MillerAttach.collar (hCH := hCH) (D := D) univ (ε / 2) (s / 2)) ⊆
      S2MillerRefinements.MillerAttach.collar (hCH := hCH) (D := D) univ ε s := by
  classical
  intro x hx
  cases x with
  | rem d => exact trivial
  | old z =>
    set p₀ := S2MillerRefinements.millerOffSeedPoint hCH
    set ann := S2MillerRefinements.MillerAttach.ann hCH
    have hδ : 0 < dist z.val p₀ := dist_pos.mpr z.property
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp ann.tendsto_outerRad (dist z.val p₀ / 2) (half_pos hδ)
    have hMlt : ∀ m ≥ M, ann.outerRad m < dist z.val p₀ / 2 := fun m hm ↦ by
      have h := hM m hm
      rwa [Real.dist_eq, sub_zero, abs_of_pos (ann.outerRad_pos m)] at h
    let B : Set (S2MillerRefinements.MillerAttach hCH D) :=
      S2MillerRefinements.MillerAttach.old ''
        (Subtype.val ⁻¹' Metric.ball z.val (dist z.val p₀ / 2))
    have hBo : IsOpen B :=
      S2MillerRefinements.MillerAttach.isOpenEmbedding_old.isOpenMap _
        (Metric.isOpen_ball.preimage continuous_subtype_val)
    have hzB : S2MillerRefinements.MillerAttach.old z ∈ B :=
      ⟨z, Metric.mem_ball_self (half_pos hδ), rfl⟩
    let piece (m : ℕ) : Set (S2MillerRefinements.MillerAttach hCH D) :=
      S2MillerRefinements.MillerAttach.old ''
        (Subtype.val ⁻¹' (Metric.ball p₀ (ε / 2) ∩
          S2MillerRefinements.MillerAttach.slotBall hCH (Nat.unpair m).1 (Nat.unpair m).2 (s / 2)))
    let I : Finset ℕ := (Finset.range M).filter fun m ↦
      S2MillerRefinements.MillerAttach.denseMem (D := D) univ (Nat.unpair m).1
    have hsub : B ∩ S2MillerRefinements.MillerAttach.collar (hCH := hCH) (D := D)
        univ (ε / 2) (s / 2) ⊆ ⋃ m ∈ (I : Set ℕ), piece m := by
      rintro _ ⟨⟨w, hwB, rfl⟩, hwε, n, k, hdn, hwb⟩
      have hpair_lt : Nat.pair n k < M := by
        by_contra hge
        have hout := hMlt (Nat.pair n k) (not_lt.mp hge)
        have hann := S2MillerRefinements.MillerAttach.slotBall_subset_annulus
          (by linarith : s / 2 ≤ 2) hwb
        have hlt_out : dist w.val p₀ < dist z.val p₀ / 2 := hann.2.trans hout
        have htri : dist z.val p₀ ≤ dist z.val w.val + dist w.val p₀ := dist_triangle _ _ _
        have hzw : dist z.val w.val < dist z.val p₀ / 2 := by
          rw [dist_comm]
          exact Metric.mem_ball.mp hwB
        linarith
      refine mem_iUnion₂.mpr ⟨Nat.pair n k, ?_, w, ⟨hwε, ?_⟩, rfl⟩
      · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hpair_lt, by simpa using hdn⟩)
      · simpa using hwb
    have hzcl : S2MillerRefinements.MillerAttach.old z ∈
        closure (⋃ m ∈ (I : Set ℕ), piece m) := by
      refine closure_mono hsub ?_
      rw [mem_closure_iff] at hx ⊢
      intro O hOo hzO
      obtain ⟨y, hyOB, hyC⟩ := hx (O ∩ B) (hOo.inter hBo) ⟨hzO, hzB⟩
      exact ⟨y, hyOB.1, hyOB.2, hyC⟩
    rw [Set.Finite.closure_biUnion (Finset.finite_toSet I)] at hzcl
    obtain ⟨m, hmI, hzm⟩ := mem_iUnion₂.mp hzcl
    have hdn : S2MillerRefinements.MillerAttach.denseMem (D := D) univ (Nat.unpair m).1 :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hmI)).2
    have hz_in_cl : z.val ∈ closure (Metric.ball p₀ (ε / 2) ∩
        S2MillerRefinements.MillerAttach.slotBall hCH
          (Nat.unpair m).1 (Nat.unpair m).2 (s / 2)) := by
      rw [mem_closure_iff]
      intro V hVo hzV
      let O : Set (S2MillerRefinements.MillerAttach hCH D) :=
        S2MillerRefinements.MillerAttach.old '' (Subtype.val ⁻¹' V)
      have hOo : IsOpen O :=
        S2MillerRefinements.MillerAttach.isOpenEmbedding_old.isOpenMap _
          (hVo.preimage continuous_subtype_val)
      obtain ⟨_, ⟨w, hwV, rfl⟩, ⟨w', hw'p, hweq⟩⟩ :=
        mem_closure_iff.mp hzm O hOo ⟨z, hzV, rfl⟩
      cases hweq
      exact ⟨w.val, hwV, hw'p⟩
    have hz_ball : z.val ∈ Metric.ball p₀ ε := by
      have h1 : z.val ∈ closure (Metric.ball p₀ (ε / 2)) :=
        closure_mono inter_subset_left hz_in_cl
      have h2 : z.val ∈ Metric.closedBall p₀ (ε / 2) := Metric.closure_ball_subset_closedBall h1
      exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp h2) (half_lt_self hε))
    have hz_slot : z.val ∈ S2MillerRefinements.MillerAttach.slotBall hCH
        (Nat.unpair m).1 (Nat.unpair m).2 s := by
      have h1 : z.val ∈ closure (S2MillerRefinements.MillerAttach.slotBall hCH
          (Nat.unpair m).1 (Nat.unpair m).2 (s / 2)) :=
        closure_mono inter_subset_right hz_in_cl
      have h2 : z.val ∈ S2MillerRefinements.MillerAttach.slotClosedBall hCH
          (Nat.unpair m).1 (Nat.unpair m).2 (s / 2) :=
        Metric.closure_ball_subset_closedBall h1
      have hrad : 0 < ann.rad (Nat.pair (Nat.unpair m).1 (Nat.unpair m).2) := ann.rad_pos _
      have hlt : (s / 2) * ann.rad (Nat.pair (Nat.unpair m).1 (Nat.unpair m).2) <
          s * ann.rad (Nat.pair (Nat.unpair m).1 (Nat.unpair m).2) :=
        mul_lt_mul_of_pos_right (half_lt_self hs) hrad
      exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp h2) hlt)
    exact ⟨hz_ball, (Nat.unpair m).1, (Nat.unpair m).2, hdn, hz_slot⟩

/-- Whenever `D` is compact and separable, `MillerAttach hCH D` is paracompact. -/
theorem millerAttach_paracompactSpace_of_compactSpace
    {hCH : Cardinal.continuum.{0} = Cardinal.aleph 1}
    {D : Type*} [TopologicalSpace D] [SeparableSpace D] [CompactSpace D] :
    ParacompactSpace (S2MillerRefinements.MillerAttach hCH D) := by
  classical
  rcases isEmpty_or_nonempty D with hE | hNE
  · let e : S2MillerRefinements.Punctured hCH ≃ₜ S2MillerRefinements.MillerAttach hCH D :=
      S2MillerRefinements.MillerAttach.isOpenEmbedding_old.toHomeomorphOfSurjective fun x ↦ by
        cases x with
        | old z => exact ⟨z, rfl⟩
        | rem d => exact isEmptyElim d
    exact e.symm.isClosedEmbedding.paracompactSpace
  · refine paracompactSpace_iff_sets.mpr fun U hUo hU ↦ ?_
    have hrem_compact : IsCompact
        (range (S2MillerRefinements.MillerAttach.rem (hCH := hCH) (D := D))) := by
      rw [← image_univ]
      exact isCompact_univ.image S2MillerRefinements.MillerAttach.continuous_rem
    obtain ⟨Fcov, hFcov_sub, hFcov_fin, hFcov_cov⟩ :=
      hrem_compact.elim_finite_subcover_image (c := id) hUo
        (by simp [← sUnion_eq_biUnion, hU])
    let W : Set (S2MillerRefinements.MillerAttach hCH D) := ⋃₀ Fcov
    have hWo : IsOpen W := isOpen_sUnion fun u hu ↦ hUo u (hFcov_sub hu)
    have hremW : range (S2MillerRefinements.MillerAttach.rem (hCH := hCH) (D := D)) ⊆ W := by
      simpa [W, sUnion_eq_biUnion] using hFcov_cov
    have hcol (d : D) : ∃ (V : Set D) (ε s : ℝ), IsOpen V ∧ d ∈ V ∧ 0 < ε ∧ 0 < s ∧ s ≤ 1 ∧
        S2MillerRefinements.MillerAttach.collar (hCH := hCH) V ε s ⊆ W :=
      (S2MillerRefinements.MillerAttach.isOpen_iff.mp hWo).2 d (hremW ⟨d, rfl⟩)
    choose Vd εd sd hVdo hdVd hεd hsd hsd1 hcolW using hcol
    obtain ⟨sf, hsf⟩ := isCompact_univ.elim_finite_subcover Vd hVdo
      (fun d _ ↦ mem_iUnion.mpr ⟨d, hdVd d⟩)
    have hsfne : sf.Nonempty := by
      obtain ⟨d₀⟩ := hNE
      obtain ⟨d, hds, -⟩ := mem_iUnion₂.mp (hsf (mem_univ d₀))
      exact ⟨d, hds⟩
    let ε : ℝ := sf.inf' hsfne εd
    let s : ℝ := sf.inf' hsfne sd
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff hsfne).mpr fun d _ ↦ hεd d
    have hs_pos : 0 < s := (Finset.lt_inf'_iff hsfne).mpr fun d _ ↦ hsd d
    have hs_le1 : s ≤ 1 := by
      obtain ⟨d, hds⟩ := hsfne
      exact (Finset.inf'_le sd hds).trans (hsd1 d)
    let G₁ : Set (S2MillerRefinements.MillerAttach hCH D) :=
      S2MillerRefinements.MillerAttach.collar (hCH := hCH) univ (ε / 2) (s / 2)
    let G₂ : Set (S2MillerRefinements.MillerAttach hCH D) :=
      S2MillerRefinements.MillerAttach.collar (hCH := hCH) univ ε s
    have hG₁o : IsOpen G₁ :=
      S2MillerRefinements.MillerAttach.isOpen_collar isOpen_univ (half_pos hε_pos) (half_pos hs_pos)
        (by linarith)
    have hG₂o : IsOpen G₂ :=
      S2MillerRefinements.MillerAttach.isOpen_collar isOpen_univ hε_pos hs_pos hs_le1
    have hclG₁ : closure G₁ ⊆ G₂ := closure_collar_univ_subset hε_pos hs_pos hs_le1
    have hG₂W : G₂ ⊆ W := by
      intro x hx
      cases x with
      | rem d => exact hremW ⟨d, rfl⟩
      | old z =>
        obtain ⟨hzε, n, k, ⟨d, -, hseq⟩, hzs⟩ := hx
        obtain ⟨d', hd's, hdd'⟩ := mem_iUnion₂.mp (hsf (mem_univ d))
        refine hcolW d' ⟨Metric.ball_subset_ball (Finset.inf'_le εd hd's) hzε,
          n, k, ⟨d, hdd', hseq⟩, ?_⟩
        exact Metric.ball_subset_ball
          (mul_le_mul_of_nonneg_right (Finset.inf'_le sd hd's)
            ((S2MillerRefinements.MillerAttach.ann hCH).rad_pos _).le) hzs
    let P := S2MillerRefinements.Punctured hCH
    let Ocl : Set P := S2MillerRefinements.MillerAttach.old ⁻¹' (closure G₁)ᶜ
    have hOclo : IsOpen Ocl :=
      isClosed_closure.isOpen_compl.preimage S2MillerRefinements.MillerAttach.continuous_old
    let Og₂ : Set P := S2MillerRefinements.MillerAttach.old ⁻¹' G₂
    have hOg₂o : IsOpen Og₂ := hG₂o.preimage S2MillerRefinements.MillerAttach.continuous_old
    let C : Set (Set P) :=
      insert Og₂ ((fun u ↦ S2MillerRefinements.MillerAttach.old ⁻¹' u ∩ Ocl) '' U)
    have hCo : ∀ c ∈ C, IsOpen c := by
      rintro c (rfl | ⟨u, huU, rfl⟩)
      · exact hOg₂o
      · exact ((hUo u huU).preimage S2MillerRefinements.MillerAttach.continuous_old).inter hOclo
    have hCcov : ⋃₀ C = univ := eq_univ_of_forall fun z ↦ by
      by_cases hzcl : S2MillerRefinements.MillerAttach.old z ∈ closure G₁
      · exact mem_sUnion.mpr ⟨Og₂, Or.inl rfl, hclG₁ hzcl⟩
      · obtain ⟨u, huU, hzu⟩ :=
          mem_sUnion.mp (hU ▸ mem_univ (S2MillerRefinements.MillerAttach.old z))
        exact mem_sUnion.mpr ⟨_, Or.inr ⟨u, huU, rfl⟩, hzu, hzcl⟩
    have hPpara : ParacompactSpace P := inferInstance
    obtain ⟨R, hRo, hRcov, hRlf, hRref⟩ := paracompactSpace_iff_sets.mp hPpara C hCo hCcov
    let Wp : Set (Set P) :=
      {r ∈ R | r ⊆ Ocl ∧ ∃ u ∈ U, S2MillerRefinements.MillerAttach.old '' r ⊆ u}
    let V1 : Set (Set (S2MillerRefinements.MillerAttach hCH D)) := (fun u ↦ u ∩ G₂) '' Fcov
    let V2 : Set (Set (S2MillerRefinements.MillerAttach hCH D)) :=
      (fun r ↦ S2MillerRefinements.MillerAttach.old '' r) '' Wp
    refine ⟨V1 ∪ V2, ?_, ?_, ?_, ?_⟩
    · rintro v (⟨u, huF, rfl⟩ | ⟨r, hrWp, rfl⟩)
      · exact (hUo u (hFcov_sub huF)).inter hG₂o
      · exact S2MillerRefinements.MillerAttach.isOpenEmbedding_old.isOpenMap r (hRo r hrWp.1)
    · apply eq_univ_of_forall
      intro x
      by_cases hxG₂ : x ∈ G₂
      · obtain ⟨u, huF, hxu⟩ := mem_sUnion.mp (hG₂W hxG₂)
        exact mem_sUnion.mpr ⟨u ∩ G₂, Or.inl ⟨u, huF, rfl⟩, hxu, hxG₂⟩
      · cases x with
        | rem d => exact (hxG₂ trivial).elim
        | old z =>
          obtain ⟨r, hrR, hzr⟩ := mem_sUnion.mp (hRcov ▸ mem_univ z)
          obtain ⟨c, hcC, hrc⟩ := hRref r hrR
          rcases hcC with rfl | ⟨u, huU, rfl⟩
          · exact (hxG₂ (hrc hzr)).elim
          · refine mem_sUnion.mpr ⟨_, Or.inr ⟨r, ⟨hrR, fun w hw ↦ (hrc hw).2, u, huU, ?_⟩, rfl⟩,
              ⟨z, hzr, rfl⟩⟩
            rintro _ ⟨w, hw, rfl⟩
            exact (hrc hw).1
    · rw [locallyFinite_subtype_iff]
      intro x
      have hV1fin : V1.Finite := hFcov_fin.image _
      have hV2lf : ∃ t ∈ 𝓝 x, {v ∈ V2 | (v ∩ t).Nonempty}.Finite := by
        cases x with
        | rem d =>
          refine ⟨G₁, hG₁o.mem_nhds trivial, ?_⟩
          have hemp : {v ∈ V2 | (v ∩ G₁).Nonempty} = ∅ := by
            ext v
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
            rintro ⟨r, hrWp, rfl⟩ ⟨_, ⟨z, hzr, rfl⟩, hzG₁⟩
            exact hrWp.2.1 hzr (subset_closure hzG₁)
          rw [hemp]
          exact finite_empty
        | old z =>
          obtain ⟨t, ht, hfin⟩ := locallyFinite_subtype_iff.mp hRlf z
          obtain ⟨O, hOt, hOo, hzO⟩ := mem_nhds_iff.mp ht
          refine ⟨S2MillerRefinements.MillerAttach.old '' O,
            S2MillerRefinements.MillerAttach.isOpenEmbedding_old.isOpenMap O hOo |>.mem_nhds
              ⟨z, hzO, rfl⟩, ?_⟩
          have hsub : {v ∈ V2 | (v ∩ S2MillerRefinements.MillerAttach.old '' O).Nonempty} ⊆
              (fun r ↦ S2MillerRefinements.MillerAttach.old '' r) ''
                {r ∈ R | (r ∩ t).Nonempty} := by
            rintro v ⟨⟨r, hrWp, rfl⟩, ⟨_, ⟨z₁, hz₁r, rfl⟩, ⟨z₂, hz₂O, heq⟩⟩⟩
            cases heq
            exact ⟨r, ⟨hrWp.1, ⟨z₁, hz₁r, hOt hz₂O⟩⟩, rfl⟩
          exact (hfin.image _).subset hsub
      obtain ⟨t, ht, hV2fin⟩ := hV2lf
      refine ⟨t, ht, (hV1fin.union hV2fin).subset ?_⟩
      rintro v ⟨(h1 | h2), hne⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h2, hne⟩
    · rintro v (⟨u, huF, rfl⟩ | ⟨r, hrWp, rfl⟩)
      · exact ⟨u, hFcov_sub huF, inter_subset_left⟩
      · exact hrWp.2.2

/-- `MillerTwoLimit` is paracompact. -/
theorem millerTwoLimit_paracompactSpace (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ParacompactSpace (T1NonLocallyConnectedBiconnected.MillerTwoLimit hCH) :=
  millerAttach_paracompactSpace_of_compactSpace

/-- Whenever `D` is Lindelöf and separable, `MillerAttach hCH D` is Lindelöf. -/
theorem millerAttach_lindelofSpace {hCH : Cardinal.continuum.{0} = Cardinal.aleph 1} {D : Type*}
    [TopologicalSpace D] [SeparableSpace D] [LindelofSpace D] :
    LindelofSpace (S2MillerRefinements.MillerAttach hCH D) := by
  rw [← isLindelof_univ_iff]
  have huniv : (univ : Set (S2MillerRefinements.MillerAttach hCH D)) =
      range (S2MillerRefinements.MillerAttach.old (hCH := hCH) (D := D)) ∪
      range (S2MillerRefinements.MillerAttach.rem (hCH := hCH) (D := D)) := by
    ext x
    cases x <;> simp
  rw [huniv]
  have hold : IsLindelof (range (S2MillerRefinements.MillerAttach.old (hCH := hCH) (D := D))) := by
    rw [← image_univ]
    exact isLindelof_univ.image S2MillerRefinements.MillerAttach.continuous_old
  have hrem : IsLindelof (range (S2MillerRefinements.MillerAttach.rem (hCH := hCH) (D := D))) := by
    rw [← image_univ]
    exact isLindelof_univ.image S2MillerRefinements.MillerAttach.continuous_rem
  exact hold.union hrem

/-- `MillerArensFort` is paracompact, being Lindelöf and perfectly normal (hence countably
paracompact). -/
theorem millerArensFort_paracompactSpace (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ParacompactSpace (S2MillerRefinements.MillerArensFort hCH) := by
  let _ : LindelofSpace (S2MillerRefinements.MillerArensFort hCH) := millerAttach_lindelofSpace
  let _ : PerfectlyNormalSpace (S2MillerRefinements.MillerArensFort hCH) :=
    S2MillerRefinements.MillerArensFort.perfectlyNormalSpace hCH
  let _ : CountablyParacompactSpace (S2MillerRefinements.MillerArensFort hCH) :=
    countablyParacompactSpace_of_perfectlyNormalSpace
  exact paracompactSpace_of_lindelofSpace_of_countablyParacompactSpace

/-- `MillerDiamondCompact` is paracompact, since its attached remainder is compact. -/
theorem millerDiamondCompact_paracompactSpace (hdiam : OrdinalCombinatorics.Diamond) :
    ParacompactSpace (S2MillerRefinements.MillerDiamondCompact hdiam) :=
  millerAttach_paracompactSpace_of_compactSpace

/-- `MillerFranklinPower` is not paracompact: its closed remainder `ℕ → FranklinRajagopalan`
is sequentially compact (hence countably compact) and not compact, so not paracompact. -/
theorem millerFranklinPower_not_paracompactSpace (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ¬ParacompactSpace (S2MillerRefinements.MillerFranklinPower hCH) := by
  intro _
  let _ : ParacompactSpace (ℕ → FranklinRajagopalan) :=
    S2MillerRefinements.MillerAttach.isClosedEmbedding_rem.paracompactSpace
  let _ : SeqCompactSpace (ℕ → FranklinRajagopalan) := inferInstance
  let _ : CountablyCompactSpace (ℕ → FranklinRajagopalan) :=
    isCountablyCompact_univ_iff.mp isSeqCompact_univ.isCountablyCompact
  exact FranklinRajagopalanPower.not_compactSpace
    compactSpace_of_paracompactSpace_of_countablyCompactSpace

/-! ### 12: `UltrafilterCap` (and the punctured-fan ultrafilter attachment) is not paracompact -/

/-- Every ultrafilter cap `UltrafilterCap K` fails paracompactness: choosing an infinite set
`B ⊆ ℕ` whose complement lies in `hyperfilter ℕ`, the open cover `{(natPt '' (B \ {b}))ᶜ | b ∈ B}`
has no locally finite open refinement because every pair of open neighbourhoods of points in `ℕ`
intersects. -/
theorem ultrafilterCap_not_paracompactSpace {D : Type} [TopologicalSpace D] {K : Set D} :
    ¬ParacompactSpace (UltrafilterCap K) := by
  intro _
  let E : Set ℕ := {n | Even n}
  have hEinf : E.Infinite := Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ 2 * n) (fun m n h ↦ by dsimp at h; omega)
    (fun n ↦ ⟨n, by omega⟩)
  have hEcinf : Eᶜ.Infinite := Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ 2 * n + 1) (fun m n h ↦ by dsimp at h; omega)
    (fun n h ↦ by rcases h with ⟨k, hk⟩; omega)
  obtain ⟨B, hBinf, hBc⟩ : ∃ B : Set ℕ, B.Infinite ∧ Bᶜ ∈ Filter.hyperfilter ℕ := by
    by_cases hE : E ∈ Filter.hyperfilter ℕ
    · exact ⟨Eᶜ, hEcinf, by simpa using hE⟩
    · exact ⟨E, hEinf, Ultrafilter.compl_mem_iff_notMem.mpr hE⟩
  let W : B → Set (UltrafilterCap K) := fun b ↦ (UltrafilterCap.natPt '' (B \ {b.val}))ᶜ
  have hWopen : ∀ b : B, IsOpen (W b) := fun b ↦ by
    apply UltrafilterCap.isOpen_of_large
    · rw [preimage_compl]
      have hemp : UltrafilterCap.basePt (K := K) ⁻¹'
          (UltrafilterCap.natPt '' (B \ {b.val})) = ∅ := by
        ext d
        simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro _ _ h
        exact Sum.inl_ne_inr h
      rw [hemp, compl_empty]
      exact isOpen_univ
    · exact Filter.mem_of_superset hBc fun n hn ⟨m, hm, heq⟩ ↦ hn (Sum.inl.inj heq ▸ hm.1)
  have hWcov : ⋃ b : B, W b = univ := by
    obtain ⟨b₀, hb₀⟩ := hBinf.nonempty
    refine eq_univ_of_forall fun x ↦ ?_
    cases x with
    | inr d =>
      refine mem_iUnion.mpr ⟨⟨b₀, hb₀⟩, ?_⟩
      rintro ⟨n, _, h⟩
      exact Sum.inl_ne_inr h
    | inl n =>
      by_cases hn : n ∈ B
      · refine mem_iUnion.mpr ⟨⟨n, hn⟩, ?_⟩
        rintro ⟨m, ⟨_, hmn⟩, h⟩
        exact hmn (Sum.inl.inj h)
      · refine mem_iUnion.mpr ⟨⟨b₀, hb₀⟩, ?_⟩
        rintro ⟨m, ⟨hmB, _⟩, h⟩
        exact hn (Sum.inl.inj h ▸ hmB)
  obtain ⟨V, hVo, hVcov, hVlf, hVW⟩ := precise_refinement W hWopen hWcov
  have hmem (b : B) : UltrafilterCap.natPt b.val ∈ V b := by
    obtain ⟨b', hb'⟩ := mem_iUnion.mp (hVcov.symm ▸ mem_univ (UltrafilterCap.natPt b.val))
    have hbb' : b = b' := by
      by_contra hne
      exact hVW b' hb' ⟨b.val, ⟨b.property, fun h ↦ hne (Subtype.ext h)⟩, rfl⟩
    simpa [hbb'] using hb'
  obtain ⟨O, hOmem, hOfin⟩ := hVlf (UltrafilterCap.natPt 0)
  obtain ⟨O', hO'sub, hO'open, h0O'⟩ := mem_nhds_iff.mp hOmem
  have hall : {b : B | (V b ∩ O).Nonempty} = univ := eq_univ_of_forall fun b ↦ by
    obtain ⟨x, hxV, hxO'⟩ := UltrafilterCap.meets_of_attached (x := UltrafilterCap.natPt b.val)
      (y := UltrafilterCap.natPt 0) trivial trivial (hVo b) hO'open (hmem b) h0O'
    exact ⟨x, hxV, hO'sub hxO'⟩
  rw [hall] at hOfin
  exact hBinf (Set.finite_coe_iff.mp (Set.finite_univ_iff.mp hOfin))

/-- The ultrafilter attachment of the punctured Knaster–Kuratowski fan with a point is not
paracompact. -/
theorem ultrafilterAttachmentPuncturedFanPoint_not_paracompactSpace :
    ¬ParacompactSpace UltrafilterCap.fanPoint :=
  ultrafilterCap_not_paracompactSpace

end TopologyByExample.CompactParacompactProfiles
