/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Operators.OnePoint
public import LeanPool.TopologyByExample.Spaces.HewittCondensedBernsteinCone
public import LeanPool.TopologyByExample.Spaces.HewittCondensedComb
public import LeanPool.TopologyByExample.Spaces.HewittStarDoubledCircle
public import LeanPool.TopologyByExample.Spaces.HewittTelophase
public import LeanPool.TopologyByExample.Theorems.ArcConnectedness

/-!
# One-point compactifications of Hewitt condensations

We take the Alexandroff one-point compactification `OnePoint X` of four strongly connected Hewitt
condensations:

1. `TopologyByExample.OpcHewittCondensedComb := OnePoint HewittCondensedComb`:
   compact, T₁, non-Hausdorff, strongly connected, arc connected, not locally connected.
2. `TopologyByExample.OpcHewittCondensedBernsteinCone := OnePoint HewittCondensedBernsteinCone`:
   compact, T₁, non-Hausdorff, strongly connected, arc connected, locally connected, not locally
   path connected.
3. `TopologyByExample.OpcHewittStarDoubledCircle := OnePoint HewittStarDoubledCircle`:
   compact, T₁, non-Hausdorff, strongly connected, arc connected, locally path connected, not
   locally arc connected.
4. `TopologyByExample.OpcHewittTelophase := OnePoint HewittTelophase`:
   compact, T₁, non-Hausdorff, strongly connected, path connected, locally arc connected, not arc
   connected.

The common geometric mechanism is that every level of every attached Bernstein–Niemytzki corkscrew
contains a closed embedded horizontal ray `[0, ∞) → Condensed B attach` (at height `y = 1` in the
Niemytzki plane). Consequently, no point with an attached corkscrew has a compact neighbourhood,
making `OnePoint (Condensed B attach)` non-Hausdorff and strongly connected, while every open
neighbourhood `U` of such a point contains an injective path into `OnePoint (Condensed B attach)`
reaching `∞` strictly inside that corkscrew copy.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace OnePoint
open scoped unitInterval

namespace TopologyByExample

/-! ### General `OnePoint` lemmas -/

private theorem denseRange_coe_of_noncompact {X : Type*} [TopologicalSpace X]
    (hnc : ¬CompactSpace X) : DenseRange ((↑) : X → OnePoint X) := by
  rw [DenseRange, dense_iff_inter_open]
  intro U hUo hUne
  obtain ⟨z, hzU⟩ := hUne
  cases z with
  | coe x => exact ⟨(x : OnePoint X), hzU, x, rfl⟩
  | infty =>
    have hcomp : IsCompact (((↑) : X → OnePoint X) ⁻¹' U)ᶜ :=
      ((OnePoint.isOpen_iff_of_mem hzU).mp hUo).2
    have hne : (((↑) : X → OnePoint X) ⁻¹' U).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      rw [hemp, compl_empty] at hcomp
      exact hnc (isCompact_univ_iff.mp hcomp)
    obtain ⟨x, hx⟩ := hne
    exact ⟨(x : OnePoint X), hx, x, rfl⟩

private theorem stronglyConnectedSpace_onePoint {X : Type*} [TopologicalSpace X]
    [StronglyConnectedSpace X] (hnc : ¬CompactSpace X) : StronglyConnectedSpace (OnePoint X) := by
  refine ⟨fun f x y ↦ ?_⟩
  have hdense := denseRange_coe_of_noncompact hnc
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    have heq : (f : OnePoint X → ℝ) = fun _ ↦ f (x₀ : OnePoint X) := by
      refine hdense.equalizer f.continuous continuous_const (funext fun a ↦ ?_)
      exact StronglyConnectedSpace.apply_eq_apply
        (f.comp ⟨(↑), OnePoint.continuous_coe⟩) a x₀
    exact (congrFun heq x).trans (congrFun heq y).symm
  · exfalso
    have : IsEmpty X := not_nonempty_iff.mp hX
    exact hnc inferInstance

private theorem locallyArcConnectedSpace_of_onePoint {X : Type*} [TopologicalSpace X]
    [LocallyArcConnectedSpace (OnePoint X)] : LocallyArcConnectedSpace X := by
  refine ⟨fun x U hUo hxU ↦ ?_⟩
  have hU' : IsOpen (((↑) : X → OnePoint X) '' U) := OnePoint.isOpenEmbedding_coe.isOpenMap U hUo
  obtain ⟨V', hV'o, hxV', hV'sub, hV'arc⟩ :=
    LocallyArcConnectedSpace.exists_open (x : OnePoint X) _ hU' ⟨x, hxU, rfl⟩
  let V : Set X := ((↑) : X → OnePoint X) ⁻¹' V'
  have hVo : IsOpen V := hV'o.preimage OnePoint.continuous_coe
  have hxV : x ∈ V := hxV'
  have hVsub : V ⊆ U := fun y hy ↦ by
    obtain ⟨z, hzU, hzy⟩ := hV'sub hy
    exact (OnePoint.coe_injective hzy) ▸ hzU
  have hVarc : ArcConnectedSpace V := by
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ hne ↦ ?_⟩
    have hne' : (⟨(a : OnePoint X), ha⟩ : V') ≠ ⟨(b : OnePoint X), hb⟩ := fun h ↦
      hne (Subtype.ext (OnePoint.coe_injective (congrArg Subtype.val h)))
    obtain ⟨p, hp_inj⟩ := hV'arc.exists_injective_path _ _ hne'
    have hmemU : ∀ t : unitInterval, (p t : OnePoint X) ∈ range ((↑) : X → OnePoint X) := by
      intro t
      obtain ⟨z, _, hz⟩ := hV'sub (p t).property
      exact ⟨z, hz⟩
    let qfun : unitInterval → V := fun t ↦
      ⟨(hmemU t).choose, by
        have hEq : ((hmemU t).choose : OnePoint X) = (p t : OnePoint X) := (hmemU t).choose_spec
        change ((hmemU t).choose : OnePoint X) ∈ V'
        rw [hEq]
        exact (p t).property⟩
    have hq_coe : ∀ t : unitInterval, ((qfun t : X) : OnePoint X) = (p t : OnePoint X) :=
      fun t ↦ (hmemU t).choose_spec
    have hq_cont : Continuous qfun := by
      rw [continuous_induced_rng]
      exact OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
        (by simpa [Function.comp_def, hq_coe] using continuous_subtype_val.comp p.continuous)
    refine ⟨{
      toFun := qfun
      continuous_toFun := hq_cont
      source' :=
        Subtype.ext (OnePoint.coe_injective ((hq_coe 0).trans (congrArg Subtype.val p.source)))
      target' :=
        Subtype.ext (OnePoint.coe_injective ((hq_coe 1).trans (congrArg Subtype.val p.target)))
    }, fun s t hst ↦ hp_inj (Subtype.ext ((hq_coe s).symm.trans
        ((congrArg (fun z : V ↦ ((z : X) : OnePoint X)) hst).trans (hq_coe t))))⟩
  exact ⟨V, hVo, hxV, hVsub, hVarc⟩

private theorem locallyPathConnectedSpace_onePoint {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X]
    (hinf : ∀ W : Set (OnePoint X), IsOpen W → (∞ : OnePoint X) ∈ W →
      ∃ V : Set (OnePoint X), IsOpen V ∧ (∞ : OnePoint X) ∈ V ∧ V ⊆ W ∧ IsPathConnected V) :
    LocallyPathConnectedSpace (OnePoint X) := by
  constructor
  intro z
  rw [hasBasis_self]
  intro U hU
  obtain ⟨W, hWU, hWo, hzW⟩ := mem_nhds_iff.mp hU
  cases z with
  | infty =>
    obtain ⟨V, hVo, hinfV, hVW, hVpc⟩ := hinf W hWo hzW
    exact ⟨V, hVo.mem_nhds hinfV, hVpc, hVW.trans hWU⟩
  | coe x =>
    have hWpre : IsOpen (((↑) : X → OnePoint X) ⁻¹' W) := hWo.preimage OnePoint.continuous_coe
    obtain ⟨V, ⟨hVnhds, hVpc⟩, hVsub⟩ :=
      (LocallyPathConnectedSpace.path_connected_basis x).mem_iff.mp (hWpre.mem_nhds hzW)
    refine ⟨((↑) : X → OnePoint X) '' V, ?_, hVpc.image OnePoint.continuous_coe, ?_⟩
    · exact OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds hVnhds
    · rintro _ ⟨y, hy, rfl⟩; exact hWU (hVsub hy)

private theorem locallyArcConnectedSpace_onePoint {X : Type*} [TopologicalSpace X]
    [LocallyArcConnectedSpace X]
    (hinf : ∀ W : Set (OnePoint X), IsOpen W → (∞ : OnePoint X) ∈ W →
      ∃ V : Set (OnePoint X), IsOpen V ∧ (∞ : OnePoint X) ∈ V ∧ V ⊆ W ∧ ArcConnectedSpace V) :
    LocallyArcConnectedSpace (OnePoint X) := by
  refine ⟨fun z U hUo hzU ↦ ?_⟩
  cases z with
  | infty => exact hinf U hUo hzU
  | coe x =>
    have hUpre : IsOpen (((↑) : X → OnePoint X) ⁻¹' U) := hUo.preimage OnePoint.continuous_coe
    obtain ⟨V, hVo, hxV, hVsub, hVarc⟩ :=
      LocallyArcConnectedSpace.exists_open x _ hUpre hzU
    refine ⟨((↑) : X → OnePoint X) '' V, OnePoint.isOpenEmbedding_coe.isOpenMap V hVo,
      ⟨x, hxV, rfl⟩, image_subset_iff.mpr hVsub, ?_⟩
    let e : V ≃ₜ ((↑) : X → OnePoint X) '' V :=
      (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage V)
    exact (Homeomorph.arcConnectedSpace_iff e).mp hVarc

/-! ### Closed horizontal rays and arcs to `∞` in `OnePoint (Condensed B attach)` -/

namespace HewittBaseCondensation

open DoubleJones
open BernsteinNiemytzkiCorkscrew (gluing)

/-- Horizontal ray `[0, ∞) → Niemytzki` at height `y = 1`. -/
private def rayNiemytzki (r : Ici (0 : ℝ)) : Niemytzki :=
  Niemytzki.ofUpper ⟨(r.val, 1), zero_lt_one⟩

private theorem rayNiemytzki_injective : Function.Injective rayNiemytzki := by
  intro a b h
  have h1 := congrArg Niemytzki.toPlane h
  simp only [rayNiemytzki, Niemytzki.toPlane_ofUpper] at h1
  exact Subtype.ext (congrArg Prod.fst h1)

private theorem continuous_rayNiemytzki : Continuous rayNiemytzki :=
  Niemytzki.isOpenEmbedding_ofUpper.continuous.comp
    (Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _)

private theorem isClosedEmbedding_rayNiemytzki : IsClosedEmbedding rayNiemytzki := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_rayNiemytzki
    rayNiemytzki_injective fun F hF ↦ ?_
  have hF' : IsClosed ((Subtype.val : Ici (0 : ℝ) → ℝ) '' F) :=
    isClosed_Ici.isClosedEmbedding_subtypeVal.isClosedMap F hF
  have hEq : rayNiemytzki '' F =
      Niemytzki.toPlane ⁻¹' (((Subtype.val : Ici (0 : ℝ) → ℝ) '' F) ×ˢ {(1 : ℝ)}) := by
    ext p
    simp only [mem_image, mem_preimage, mem_prod, mem_singleton_iff]
    constructor
    · rintro ⟨r, hrF, rfl⟩
      rw [rayNiemytzki, Niemytzki.toPlane_ofUpper]
      exact ⟨⟨r, hrF, rfl⟩, rfl⟩
    · rintro ⟨⟨r, hrF, hr1⟩, hp2⟩
      refine ⟨r, hrF, Niemytzki.toPlane_injective ?_⟩
      simp only [rayNiemytzki, Niemytzki.toPlane_ofUpper]
      exact Prod.ext hr1 hp2.symm
  rw [hEq]
  exact (hF'.prod isClosed_singleton).preimage Niemytzki.continuous_toPlane

/-- Closed embedded ray inside level `k` of `BernsteinNiemytzkiCorkscrew.Space`. -/
private def corkRaySpace (k : ℤ) (r : Ici (0 : ℝ)) : BernsteinNiemytzkiCorkscrew.Space :=
  gluing.chart k (rayNiemytzki r)

private theorem isClosedEmbedding_corkRaySpace (k : ℤ) : IsClosedEmbedding (corkRaySpace k) :=
  (gluing.closedEmbedding_chart k).comp isClosedEmbedding_rayNiemytzki

private theorem corkRaySpace_ne_tip (k : ℤ) (r : Ici (0 : ℝ)) (b : Bool) :
    corkRaySpace k r ≠ tip b := by
  cases b <;> intro h <;> cases h

/-- Closed embedded ray inside level `k` of corkscrew copy `i` in `Condensed B attach`. -/
private def corkRay {B : Type} (attach : (B ⊕ ℝ) → RawPoint B × RawPoint B)
    (i : B ⊕ ℝ) (k : ℤ) (r : Ici (0 : ℝ)) : Condensed B attach :=
  copy attach i (corkRaySpace k r)

private theorem corkRay_injective {B : Type} {attach : (B ⊕ ℝ) → RawPoint B × RawPoint B}
    (i : B ⊕ ℝ) (k : ℤ) : Function.Injective (corkRay attach i k) := by
  intro a b h
  have hraw : RawPoint.cork i (gluing.slot k (rayNiemytzki a)) (rayNiemytzki a) =
      RawPoint.cork i (gluing.slot k (rayNiemytzki b)) (rayNiemytzki b) :=
    congrArg Condensed.toRaw h
  exact rayNiemytzki_injective (RawPoint.cork.inj hraw).2.2

private theorem isClosedEmbedding_corkRay {B : Type} [TopologicalSpace B]
    {attach : (B ⊕ ℝ) → RawPoint B × RawPoint B} (i : B ⊕ ℝ) (k : ℤ) :
    IsClosedEmbedding (corkRay attach i k) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap
    ((continuous_copy (attach := attach) i).comp (isClosedEmbedding_corkRaySpace k).continuous)
    (corkRay_injective i k) fun F hF ↦ ?_
  rw [isClosed_iff]
  refine ⟨?_, fun j ↦ ?_⟩
  · have hemp : base attach ⁻¹' (corkRay attach i k '' F) = ∅ := by
      ext b
      simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro r _ h
      have hraw := congrArg Condensed.toRaw h
      cases hraw
    rw [hemp]; exact isClosed_empty
  · by_cases hij : j = i
    · subst hij
      have hcl : IsClosed (corkRaySpace k '' F) :=
        (isClosedEmbedding_corkRaySpace k).isClosedMap F hF
      have hfin : (copy attach j ⁻¹' (corkRay attach j k '' F) ∩
          ({DoubleJones.Space.neg, .pos} : Set BernsteinNiemytzkiCorkscrew.Space)).Finite :=
        (Set.finite_singleton _ |>.insert _).subset inter_subset_right
      have hEq : copy attach j ⁻¹' (corkRay attach j k '' F) =
          (corkRaySpace k '' F) ∪ (copy attach j ⁻¹' (corkRay attach j k '' F) ∩
            ({DoubleJones.Space.neg, .pos} : Set BernsteinNiemytzkiCorkscrew.Space)) := by
        ext z
        simp only [mem_preimage, mem_union, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
        constructor
        · intro hz
          cases z with
          | neg => exact Or.inr ⟨hz, Or.inl rfl⟩
          | pos => exact Or.inr ⟨hz, Or.inr rfl⟩
          | point m y =>
            left
            obtain ⟨r, hrF, hrEq⟩ := hz
            have hraw := congrArg Condensed.toRaw hrEq
            obtain ⟨_, hs, hy⟩ := RawPoint.cork.inj hraw
            refine ⟨r, hrF, ?_⟩
            change DoubleJones.Space.point (gluing.slot k (rayNiemytzki r)) (rayNiemytzki r) =
              DoubleJones.Space.point m y
            rw [hs, hy]
        · rintro (⟨r, hrF, rfl⟩ | ⟨hz, _⟩)
          · exact ⟨r, hrF, rfl⟩
          · exact hz
      rw [hEq]
      exact hcl.union hfin.isClosed
    · apply Set.Finite.isClosed
      refine (Set.finite_singleton DoubleJones.Space.pos |>.insert DoubleJones.Space.neg).subset ?_
      rintro (_ | _ | ⟨m, y⟩) hz
      · exact Or.inl rfl
      · exact Or.inr rfl
      · obtain ⟨r, _, hrEq⟩ := hz
        have hraw := congrArg Condensed.toRaw hrEq
        exact (hij (RawPoint.cork.inj hraw).1.symm).elim

private theorem not_compactSpace_Ici_zero : ¬CompactSpace (Ici (0 : ℝ)) := by
  intro hc
  have hcomp : IsCompact (Ici (0 : ℝ)) := isCompact_iff_isCompact_univ.mpr isCompact_univ
  obtain ⟨B, hB⟩ := hcomp.bddAbove
  have : max B 0 + 1 ≤ B := hB (show (0 : ℝ) ≤ max B 0 + 1 by linarith [le_max_right B 0])
  linarith [le_max_left B 0]

private theorem not_compactSpace_condensed {B : Type} [TopologicalSpace B]
    {attach : (B ⊕ ℝ) → RawPoint B × RawPoint B} : ¬CompactSpace (Condensed B attach) := fun _ ↦
  not_compactSpace_Ici_zero
    (isClosedEmbedding_corkRay (attach := attach) (.inr 0) 0).compactSpace

private theorem not_weaklyLocallyCompactSpace_of_anchor {B : Type} [TopologicalSpace B]
    {attach : (B ⊕ ℝ) → RawPoint B × RawPoint B} {x : Condensed B attach}
    {i : B ⊕ ℝ} {b : Bool} (hanch : anchor attach i b = x) :
    ¬WeaklyLocallyCompactSpace (Condensed B attach) := by
  intro hwlc
  obtain ⟨K, hKcomp, hKnhds⟩ := hwlc.exists_compact_mem_nhds x
  obtain ⟨U, hUK, hUo, hxU⟩ := mem_nhds_iff.mp hKnhds
  have hpre : IsOpen (copy attach i ⁻¹' U) := (isOpen_iff.mp hUo).2 i
  have htip : tip b ∈ copy attach i ⁻¹' U := by
    change anchor attach i b ∈ U; rwa [hanch]
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ y : Niemytzki, copy attach i (gluing.chart N y) ∈ U := by
    cases b with
    | false =>
      obtain ⟨N, hN⟩ := (gluing.isOpen_iff.mp hpre).2.1 htip
      exact ⟨N, fun y ↦ hN N le_rfl y⟩
    | true =>
      obtain ⟨N, hN⟩ := (gluing.isOpen_iff.mp hpre).2.2 htip
      exact ⟨N, fun y ↦ hN N le_rfl y⟩
  have hsub : range (corkRay attach i N) ⊆ K := by
    rintro _ ⟨r, rfl⟩
    exact hUK (hN (rayNiemytzki r))
  have hcomp_range : IsCompact (range (corkRay attach i N)) :=
    hKcomp.of_isClosed_subset (isClosedEmbedding_corkRay i N).isClosed_range hsub
  have hcomp_Ici : IsCompact (univ : Set (Ici (0 : ℝ))) := by
    have hpre_c := (isClosedEmbedding_corkRay (attach := attach) i N).isProperMap.isCompact_preimage
      hcomp_range
    simpa only [preimage_range] using hpre_c
  exact not_compactSpace_Ici_zero (isCompact_univ_iff.mp hcomp_Ici)

/-- An injective continuous path from `corkRay attach i M r₀` to `∞` along the horizontal ray at
level `M` of corkscrew `i`. -/
private def rayTailPath {B : Type} [TopologicalSpace B]
    {attach : (B ⊕ ℝ) → RawPoint B × RawPoint B} (i : B ⊕ ℝ) (M : ℤ) (r₀ : Ici (0 : ℝ)) :
    Path (corkRay attach i M r₀ : OnePoint (Condensed B attach)) ∞ where
  toFun t :=
    if h : (t : ℝ) < 1 then
      (corkRay attach i M ⟨r₀.val + (t : ℝ) / (1 - (t : ℝ)),
        add_nonneg r₀.property (div_nonneg t.property.1 (sub_nonneg.mpr t.property.2))⟩ :
        OnePoint (Condensed B attach))
    else ∞
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : (t : ℝ) < 1
    · have hopen : IsOpen {s : unitInterval | (s : ℝ) < 1} :=
        isOpen_lt continuous_subtype_val continuous_const
      let g : {s : unitInterval // (s : ℝ) < 1} → Ici (0 : ℝ) := fun s ↦
        ⟨r₀.val + (s.val : ℝ) / (1 - (s.val : ℝ)),
          add_nonneg r₀.property (div_nonneg s.val.property.1 (sub_nonneg.mpr s.val.property.2))⟩
      have hg_cont : Continuous g := by
        refine Continuous.subtype_mk ?_ _
        refine continuous_const.add ((continuous_subtype_val.comp continuous_subtype_val).div
          (continuous_const.sub (continuous_subtype_val.comp continuous_subtype_val))
          fun s ↦ sub_ne_zero.mpr (ne_of_gt s.property))
      have hcont_on : ContinuousOn
          (fun s : unitInterval ↦ (corkRay attach i M
            ⟨r₀.val + (s : ℝ) / (1 - (s : ℝ)),
              add_nonneg r₀.property (div_nonneg s.property.1 (sub_nonneg.mpr s.property.2))⟩ :
            OnePoint (Condensed B attach)))
          {s : unitInterval | (s : ℝ) < 1} :=
        continuousOn_iff_continuous_domRestrict.mpr
          ((OnePoint.continuous_coe.comp (isClosedEmbedding_corkRay i M).continuous).comp hg_cont)
      have hev : (fun s : unitInterval ↦ if h : (s : ℝ) < 1 then
          (corkRay attach i M ⟨r₀.val + (s : ℝ) / (1 - (s : ℝ)),
            add_nonneg r₀.property (div_nonneg s.property.1 (sub_nonneg.mpr s.property.2))⟩ :
            OnePoint (Condensed B attach)) else ∞) =ᶠ[𝓝 t]
          (fun s : unitInterval ↦ (corkRay attach i M ⟨r₀.val + (s : ℝ) / (1 - (s : ℝ)),
            add_nonneg r₀.property (div_nonneg s.property.1 (sub_nonneg.mpr s.property.2))⟩ :
            OnePoint (Condensed B attach))) := by
        filter_upwards [hopen.mem_nhds ht] with s hs
        simp [hs]
      exact (hcont_on.continuousAt (hopen.mem_nhds ht)).congr hev.symm
    · have ht1 : (t : ℝ) = 1 := le_antisymm t.property.2 (not_lt.mp ht)
      rw [ContinuousAt, tendsto_nhds]
      intro W hWo hmem
      have hinfW : (∞ : OnePoint (Condensed B attach)) ∈ W := by simpa [ht] using hmem
      have hKcomp : IsCompact (((↑) : Condensed B attach → OnePoint (Condensed B attach)) ⁻¹' W)ᶜ :=
        ((OnePoint.isOpen_iff_of_mem hinfW).mp hWo).2
      have hpre_comp : IsCompact (corkRay attach i M ⁻¹'
          (((↑) : Condensed B attach → OnePoint (Condensed B attach)) ⁻¹' W)ᶜ) :=
        (isClosedEmbedding_corkRay i M).isProperMap.isCompact_preimage hKcomp
      obtain ⟨Bmax, hBmax⟩ := (hpre_comp.image continuous_subtype_val).bddAbove
      let M_b : ℝ := 2 * max Bmax 0 + 4
      have hMb_pos : 0 < M_b := by linarith [le_max_right Bmax 0]
      let U_t : Set unitInterval := {s : unitInterval | 1 - 1 / M_b < (s : ℝ)}
      have hUt_open : IsOpen U_t := isOpen_lt continuous_const continuous_subtype_val
      have ht_mem : t ∈ U_t := by
        change 1 - 1 / M_b < (t : ℝ)
        rw [ht1]; linarith [one_div_pos.mpr hMb_pos]
      filter_upwards [hUt_open.mem_nhds ht_mem] with s hs
      by_cases hs1 : (s : ℝ) < 1
      · simp only [mem_preimage, hs1, ↓reduceDIte]
        by_contra hnotW
        have hmem_pre : (⟨r₀.val + (s : ℝ) / (1 - (s : ℝ)),
            add_nonneg r₀.property (div_nonneg s.property.1 (sub_nonneg.mpr s.property.2))⟩ :
            Ici (0 : ℝ)) ∈ corkRay attach i M ⁻¹'
              (((↑) : Condensed B attach → OnePoint (Condensed B attach)) ⁻¹' W)ᶜ := hnotW
        have hle : r₀.val + (s : ℝ) / (1 - (s : ℝ)) ≤ Bmax := hBmax ⟨_, hmem_pre, rfl⟩
        have h1ms_pos : 0 < 1 - (s : ℝ) := sub_pos.mpr hs1
        have h1ms_lt : 1 - (s : ℝ) < 1 / M_b := by linarith [show 1 - 1 / M_b < (s : ℝ) from hs]
        have hs_half : 1 / 2 < (s : ℝ) := by
          have : 1 / M_b < 1 / 2 :=
            one_div_lt_one_div_of_lt (by norm_num) (by linarith [le_max_right Bmax 0])
          linarith [show 1 - 1 / M_b < (s : ℝ) from hs]
        have hdiv_gt : M_b / 2 < (s : ℝ) / (1 - (s : ℝ)) := by
          rw [lt_div_iff₀ h1ms_pos]
          have h1 : (M_b / 2) * (1 - (s : ℝ)) < (M_b / 2) * (1 / M_b) :=
            mul_lt_mul_of_pos_left h1ms_lt (half_pos hMb_pos)
          have h2 : (M_b / 2) * (1 / M_b) = 1 / 2 := by field_simp [hMb_pos.ne']
          linarith
        have hMb_def : M_b = 2 * max Bmax 0 + 4 := rfl
        have hr₀_nonneg : (0 : ℝ) ≤ r₀.val := r₀.property
        linarith [hr₀_nonneg, le_max_left Bmax 0, hMb_def]
      · simp only [mem_preimage, hs1, ↓reduceDIte]
        exact hinfW
  source' := by simp
  target' := by simp

private theorem rayTailPath_injective {B : Type} [TopologicalSpace B]
    {attach : (B ⊕ ℝ) → RawPoint B × RawPoint B} (i : B ⊕ ℝ) (M : ℤ) (r₀ : Ici (0 : ℝ)) :
    Function.Injective (rayTailPath (attach := attach) i M r₀) := by
  intro a b hab
  by_cases ha : (a : ℝ) < 1 <;> by_cases hb : (b : ℝ) < 1
  · simp only [rayTailPath, Path.coe_mk_mk, ha, hb, ↓reduceDIte] at hab
    have hval := congrArg Subtype.val (corkRay_injective i M (OnePoint.coe_injective hab))
    dsimp only at hval
    have hdiv : (a : ℝ) / (1 - (a : ℝ)) = (b : ℝ) / (1 - (b : ℝ)) := by linarith
    have ha1 : (1 - (a : ℝ)) ≠ 0 := (sub_pos.mpr ha).ne'
    have hb1 : (1 - (b : ℝ)) ≠ 0 := (sub_pos.mpr hb).ne'
    have hmul : (a : ℝ) * (1 - (b : ℝ)) = (b : ℝ) * (1 - (a : ℝ)) := by
      rwa [div_eq_div_iff ha1 hb1] at hdiv
    exact Subtype.ext (by linarith)
  · simp only [rayTailPath, Path.coe_mk_mk, ha, hb, ↓reduceDIte] at hab
    exact (OnePoint.coe_ne_infty _ hab).elim
  · simp only [rayTailPath, Path.coe_mk_mk, ha, hb, ↓reduceDIte] at hab
    exact (OnePoint.coe_ne_infty _ hab.symm).elim
  · exact Subtype.ext ((le_antisymm a.property.2 (not_lt.mp ha)).trans
      (le_antisymm b.property.2 (not_lt.mp hb)).symm)

private theorem trans_injective_of_disjoint_ray {B : Type} [TopologicalSpace B]
    {attach : (B ⊕ ℝ) → RawPoint B × RawPoint B} {x : Condensed B attach}
    {i : B ⊕ ℝ} {M : ℤ} {r₀ : Ici (0 : ℝ)} {V : Set BernsteinNiemytzkiCorkscrew.Space}
    (hcopy_injOn : InjOn (copy attach i) V) (hM : ∀ y : Niemytzki, gluing.chart M y ∈ V)
    {p₁ : Path (x : OnePoint (Condensed B attach))
      (corkRay attach i M r₀ : OnePoint (Condensed B attach))}
    (hp₁_inj : Function.Injective p₁)
    (hp₁_form : ∀ u : unitInterval, ∃ z ∈ V,
      p₁ u = (copy attach i z : OnePoint (Condensed B attach)) ∧
        (u ≠ 1 → z ∉ range (corkRaySpace M))) :
    Function.Injective (p₁.trans (rayTailPath i M r₀)) := by
  let p₂ := rayTailPath (attach := attach) i M r₀
  let γ := p₁.trans p₂
  have hcross : ∀ s t : unitInterval, (s : ℝ) ≤ 1 / 2 → 1 / 2 ≤ (t : ℝ) → γ s = γ t → s = t := by
    intro s t hs ht hst
    have hgs : γ s = p₁ ⟨2 * (s : ℝ), by linarith [s.property.1], by linarith⟩ := by
      simp only [γ, Path.trans_apply, hs, ↓reduceDIte]
    by_cases ht1 : (t : ℝ) = 1
    · have hgt : γ t = ∞ := by
        have : t = 1 := Subtype.ext ht1
        rw [this, γ.target]
      obtain ⟨z, _, hz, _⟩ := hp₁_form ⟨2 * (s : ℝ), by linarith [s.property.1], by linarith⟩
      rw [hgs, hz, hgt] at hst
      exact (OnePoint.coe_ne_infty _ hst).elim
    · have ht_lt1 : 2 * (t : ℝ) - 1 < 1 := by
        have : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 ht1
        linarith
      have hgt_eq : γ t = p₂ ⟨2 * (t : ℝ) - 1, by linarith, by linarith [t.property.2]⟩ := by
        by_cases hth : (t : ℝ) = 1 / 2
        · have h0 : (⟨2 * (t : ℝ) - 1, by linarith, by linarith [t.property.2]⟩ : unitInterval) =
              0 := Subtype.ext (by change 2 * (t : ℝ) - 1 = 0; linarith)
          rw [h0, p₂.source]
          have ht_le : (t : ℝ) ≤ 1 / 2 := hth.le
          simp only [γ, Path.trans_apply, ht_le, ↓reduceDIte]
          have h1 : (⟨2 * (t : ℝ), by linarith [t.property.1], by linarith⟩ : unitInterval) = 1 :=
            Subtype.ext (by change 2 * (t : ℝ) = 1; linarith)
          rw [h1, p₁.target]
        · have hgt' : ¬(t : ℝ) ≤ 1 / 2 := not_le.mpr (lt_of_le_of_ne ht (Ne.symm hth))
          simp only [γ, Path.trans_apply, hgt', ↓reduceDIte]
      let u : unitInterval := ⟨2 * (s : ℝ), by linarith [s.property.1], by linarith⟩
      obtain ⟨z, hzV, hzu, hznot⟩ := hp₁_form u
      let r_t : Ici (0 : ℝ) := ⟨r₀.val + (2 * (t : ℝ) - 1) / (1 - (2 * (t : ℝ) - 1)),
        add_nonneg r₀.property (div_nonneg (by linarith) (by linarith))⟩
      have hgt_val : γ t = OnePoint.some (corkRay attach i M r_t) := by
        rw [hgt_eq]
        simp only [p₂, rayTailPath, Path.coe_mk_mk, ht_lt1, ↓reduceDIte, r_t]
      rw [hgs, hzu, hgt_val] at hst
      have hz_eq : z = corkRaySpace M r_t :=
        hcopy_injOn hzV (hM (rayNiemytzki r_t)) (OnePoint.coe_injective hst)
      have hu1 : u = 1 := by
        by_contra hne
        exact hznot hne ⟨r_t, hz_eq.symm⟩
      have hs_half : (s : ℝ) = 1 / 2 := by
        have : 2 * (s : ℝ) = 1 := congrArg Subtype.val hu1
        linarith
      have hr_eq : r_t = r₀ := by
        have h1 : OnePoint.some (corkRay attach i M r_t) =
            OnePoint.some (corkRay attach i M r₀) := by
          rw [← hst, ← hzu, hu1, p₁.target]
        exact corkRay_injective i M (OnePoint.coe_injective h1)
      have hdiv0 : (2 * (t : ℝ) - 1) / (1 - (2 * (t : ℝ) - 1)) = 0 := by
        have := congrArg Subtype.val hr_eq
        dsimp only [r_t] at this
        linarith
      have hnum0 : 2 * (t : ℝ) - 1 = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right (by linarith)
      exact Subtype.ext (by linarith)
  intro a b hab
  by_cases ha : (a : ℝ) ≤ 1 / 2 <;> by_cases hb : (b : ℝ) ≤ 1 / 2
  · simp only [Path.trans_apply, ha, hb, ↓reduceDIte] at hab
    have h2 := congrArg Subtype.val (hp₁_inj hab)
    exact Subtype.ext (by linarith)
  · exact hcross a b ha (le_of_not_ge hb) hab
  · exact (hcross b a hb (le_of_not_ge ha) hab.symm).symm
  · simp only [Path.trans_apply, ha, hb, ↓reduceDIte] at hab
    have h2 := congrArg Subtype.val (rayTailPath_injective i M r₀ hab)
    exact Subtype.ext (by linarith)

/-- Core arc-to-infinity theorem for `OnePoint (Condensed B attach)`: given any open neighbourhood
`U` of a point `x` to which end `b` of corkscrew `i` is attached, there is an injective path from
`coe x` to `∞` whose intermediate points all lie strictly inside corkscrew `i` and inside `U`. -/
private theorem exists_arc_to_infty_in_cork {B : Type} [TopologicalSpace B]
    {attach : (B ⊕ ℝ) → RawPoint B × RawPoint B} {U : Set (Condensed B attach)} (hUo : IsOpen U)
    {x : Condensed B attach} (hxU : x ∈ U) {i : B ⊕ ℝ} {b : Bool}
    (hanch : anchor attach i b = x) :
    ∃ γ : Path (x : OnePoint (Condensed B attach)) ∞,
      Function.Injective γ ∧
      ∀ t : unitInterval, t ≠ 0 → t ≠ 1 →
        ∃ k y, γ t = ((⟨.cork i k y⟩ : Condensed B attach) : OnePoint (Condensed B attach)) ∧
          (⟨.cork i k y⟩ : Condensed B attach) ∈ U := by
  let S := BernsteinNiemytzkiCorkscrew.Space
  have hpre_open : IsOpen (copy attach i ⁻¹' U) := (isOpen_iff.mp hUo).2 i
  have htip_mem : tip b ∈ copy attach i ⁻¹' U := by change anchor attach i b ∈ U; rwa [hanch]
  let bad : Set S := insert (tip (!b)) {z : S | z ≠ tip b ∧ z ≠ tip (!b) ∧ copy attach i z = x}
  have hbad_fin : bad.Finite := by
    refine Set.Finite.insert (tip (!b)) ?_
    cases hx : x.toRaw with
    | base _ =>
      refine Set.finite_empty.subset fun z ⟨hne1, hne2, hz⟩ ↦ ?_
      cases z with
      | neg => cases b <;> [exact (hne1 rfl).elim; exact (hne2 rfl).elim]
      | pos => cases b <;> [exact (hne2 rfl).elim; exact (hne1 rfl).elim]
      | point k y =>
        have := congrArg Condensed.toRaw hz; rw [hx] at this; cases this
    | cork j k₀ y₀ =>
      refine (Set.finite_singleton (DoubleJones.Space.point k₀ y₀)).subset
        fun z ⟨hne1, hne2, hz⟩ ↦ ?_
      cases z with
      | neg => cases b <;> [exact (hne1 rfl).elim; exact (hne2 rfl).elim]
      | pos => cases b <;> [exact (hne2 rfl).elim; exact (hne1 rfl).elim]
      | point k y =>
        have hraw := congrArg Condensed.toRaw hz
        rw [hx] at hraw
        obtain ⟨_, hk, hy⟩ := RawPoint.cork.inj hraw
        subst hk; subst hy; rfl
  let O' : Set S := (copy attach i ⁻¹' U) \ bad
  have hO'_open : IsOpen O' := hpre_open.sdiff hbad_fin.isClosed
  have htip_O' : tip b ∈ O' := by
    refine ⟨htip_mem, ?_⟩
    rintro (h | ⟨hne, _⟩)
    · cases b <;> cases h
    · exact hne rfl
  have hcopy_injOn : InjOn (copy attach i) O' := by
    intro u hu v hv huv
    have hu_no : u ≠ tip (!b) := fun h ↦ hu.2 (Or.inl h)
    have hv_no : v ≠ tip (!b) := fun h ↦ hv.2 (Or.inl h)
    by_cases hub : u = tip b
    · subst hub
      by_contra hne
      exact hv.2 (Or.inr ⟨fun h ↦ hne h.symm, hv_no, huv.symm.trans hanch⟩)
    · by_cases hvb : v = tip b
      · subst hvb
        exact (hu.2 (Or.inr ⟨hub, hu_no, huv.trans hanch⟩)).elim
      · cases u with
        | neg => cases b <;> [exact (hub rfl).elim; exact (hu_no rfl).elim]
        | pos => cases b <;> [exact (hu_no rfl).elim; exact (hub rfl).elim]
        | point ku yu =>
          cases v with
          | neg => cases b <;> [exact (hvb rfl).elim; exact (hv_no rfl).elim]
          | pos => cases b <;> [exact (hv_no rfl).elim; exact (hvb rfl).elim]
          | point kv yv =>
            obtain ⟨_, hk, hy⟩ := RawPoint.cork.inj (congrArg Condensed.toRaw huv)
            subst hk; subst hy; rfl
  obtain ⟨V, hVo, htipV, hVO', hVarc⟩ :=
    BernsteinNiemytzkiCorkscrew.locallyArcConnectedSpace.exists_open (tip b) O' hO'_open htip_O'
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ y : Niemytzki, gluing.chart M y ∈ V := by
    cases b with
    | false =>
      obtain ⟨N, hN⟩ := (gluing.isOpen_iff.mp hVo).2.1 htipV
      exact ⟨N, fun y ↦ hN N le_rfl y⟩
    | true =>
      obtain ⟨N, hN⟩ := (gluing.isOpen_iff.mp hVo).2.2 htipV
      exact ⟨N, fun y ↦ hN N le_rfl y⟩
  let q₀ : S := corkRaySpace M ⟨0, le_rfl⟩
  have hq₀V : q₀ ∈ V := hM (rayNiemytzki ⟨0, le_rfl⟩)
  have htip_ne_q₀ : (⟨tip b, htipV⟩ : V) ≠ ⟨q₀, hq₀V⟩ := fun h ↦
    corkRaySpace_ne_tip M ⟨0, le_rfl⟩ b (congrArg Subtype.val h).symm
  obtain ⟨α, hα_inj⟩ := hVarc.exists_injective_path ⟨tip b, htipV⟩ ⟨q₀, hq₀V⟩ htip_ne_q₀
  let R : Set S := range (corkRaySpace M)
  have hR_closed : IsClosed R := (isClosedEmbedding_corkRaySpace M).isClosed_range
  let E : Set unitInterval := (fun t ↦ (α t : S)) ⁻¹' R
  have hE_closed : IsClosed E := hR_closed.preimage (continuous_subtype_val.comp α.continuous)
  have h1E : (1 : unitInterval) ∈ E := by
    change (α 1 : S) ∈ R; rw [α.target]; exact ⟨⟨0, le_rfl⟩, rfl⟩
  have h0_notE : (0 : unitInterval) ∉ E := by
    change (α 0 : S) ∉ R; rw [α.source]
    rintro ⟨r, hr⟩; exact corkRaySpace_ne_tip M r b hr
  let t₀ : unitInterval := sInf E
  have ht₀_mem : t₀ ∈ E := hE_closed.csInf_mem ⟨1, h1E⟩ (OrderBot.bddBelow E)
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := by
    by_contra hle
    have h0 : t₀ = 0 := Subtype.ext (le_antisymm (not_lt.mp hle) t₀.property.1)
    exact h0_notE (h0 ▸ ht₀_mem)
  have ht₀_min : ∀ s : unitInterval, s < t₀ → (α s : S) ∉ R := fun s hs hmem ↦
    (not_le_of_gt hs) (csInf_le (OrderBot.bddBelow E) hmem)
  obtain ⟨r₀, hr₀⟩ := ht₀_mem
  have h_scale_mem (t : unitInterval) : (t : ℝ) * (t₀ : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg t.property.1 t₀.property.1,
      (mul_le_mul_of_nonneg_right t.property.2 t₀.property.1).trans
        (by rw [one_mul]; exact t₀.property.2)⟩
  let p₁ : Path (x : OnePoint (Condensed B attach))
      (corkRay attach i M r₀ : OnePoint (Condensed B attach)) :=
    { toFun := fun t ↦ (copy attach i (α ⟨(t : ℝ) * (t₀ : ℝ), h_scale_mem t⟩) :
        OnePoint (Condensed B attach))
      continuous_toFun :=
        OnePoint.continuous_coe.comp ((continuous_copy (attach := attach) i).comp
          (continuous_subtype_val.comp (α.continuous.comp
            (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _))))
      source' := by
        have h0 : (⟨(0 : ℝ) * (t₀ : ℝ), h_scale_mem 0⟩ : unitInterval) = 0 :=
          Subtype.ext (by simp)
        change OnePoint.some (copy attach i (α ⟨(0 : ℝ) * (t₀ : ℝ), h_scale_mem 0⟩)) =
          OnePoint.some x
        rw [h0, α.source]
        exact congrArg OnePoint.some hanch
      target' := by
        have h1 : (⟨(1 : ℝ) * (t₀ : ℝ), h_scale_mem 1⟩ : unitInterval) = t₀ :=
          Subtype.ext (by simp)
        change OnePoint.some (copy attach i (α ⟨(1 : ℝ) * (t₀ : ℝ), h_scale_mem 1⟩)) =
          OnePoint.some (corkRay attach i M r₀)
        rw [h1]
        exact congrArg (fun z : S ↦ OnePoint.some (copy attach i z)) hr₀.symm }
  have hp₁_inj : Function.Injective p₁ := by
    intro a b hab
    have hV := hcopy_injOn (hVO' (α _).property) (hVO' (α _).property) (OnePoint.coe_injective hab)
    have ht := congrArg Subtype.val (hα_inj (Subtype.ext hV))
    exact Subtype.ext (mul_right_cancel₀ ht₀_pos.ne' ht)
  have hγ_inj : Function.Injective (p₁.trans (rayTailPath i M r₀)) := by
    refine trans_injective_of_disjoint_ray (hcopy_injOn.mono hVO') hM hp₁_inj fun u ↦ ?_
    refine ⟨(α ⟨(u : ℝ) * (t₀ : ℝ), h_scale_mem u⟩ : S), (α _).property, rfl, fun hu1 ↦ ?_⟩
    have hlt : (⟨(u : ℝ) * (t₀ : ℝ), h_scale_mem u⟩ : unitInterval) < t₀ := by
      have hu_lt : (u : ℝ) < 1 := lt_of_le_of_ne u.property.2 (fun h ↦ hu1 (Subtype.ext h))
      apply Subtype.mk_lt_mk.mpr
      calc (u : ℝ) * (t₀ : ℝ) < 1 * (t₀ : ℝ) := mul_lt_mul_of_pos_right hu_lt ht₀_pos
        _ = (t₀ : ℝ) := one_mul _
    exact ht₀_min _ hlt
  refine ⟨p₁.trans (rayTailPath i M r₀), hγ_inj, fun t ht0 ht1 ↦ ?_⟩
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · have hgt : (p₁.trans (rayTailPath i M r₀)) t =
        p₁ ⟨2 * (t : ℝ), by linarith [t.property.1], by linarith⟩ := by
      simp only [Path.trans_apply, ht, ↓reduceDIte]
    let s' : unitInterval := ⟨(2 * (t : ℝ)) * (t₀ : ℝ),
      h_scale_mem ⟨2 * (t : ℝ), by linarith [t.property.1], by linarith⟩⟩
    have hs'_ne0 : s' ≠ 0 := by
      intro h
      have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (fun h0 ↦ ht0 (Subtype.ext h0.symm))
      have : (2 * (t : ℝ)) * (t₀ : ℝ) = 0 := congrArg Subtype.val h
      nlinarith
    have hα_ne_tip : (α s' : S) ≠ tip b := fun h ↦
      hs'_ne0 (hα_inj (Subtype.ext (h.trans (congrArg Subtype.val α.source).symm)))
    have hα_O' : (α s' : S) ∈ O' := hVO' (α s').property
    have hα_ne_other : (α s' : S) ≠ tip (!b) := fun h ↦ hα_O'.2 (Or.inl h)
    cases hpt : (α s' : S) with
    | neg => cases b <;> [exact (hα_ne_tip hpt).elim; exact (hα_ne_other hpt).elim]
    | pos => cases b <;> [exact (hα_ne_other hpt).elim; exact (hα_ne_tip hpt).elim]
    | point k y =>
      refine ⟨k, y, ?_, ?_⟩
      · rw [hgt]; change OnePoint.some (copy attach i (α s')) = _; rw [hpt]; rfl
      · have : copy attach i (α s') ∈ U := hα_O'.1
        rwa [hpt] at this
  · have ht_lt1 : 2 * (t : ℝ) - 1 < 1 := by
      have : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun h1 ↦ ht1 (Subtype.ext h1))
      linarith
    have hgt : (p₁.trans (rayTailPath i M r₀)) t =
        rayTailPath i M r₀ ⟨2 * (t : ℝ) - 1, by linarith, by linarith [t.property.2]⟩ := by
      simp only [Path.trans_apply, ht, ↓reduceDIte]
    let r_t : Ici (0 : ℝ) := ⟨r₀.val + (2 * (t : ℝ) - 1) / (1 - (2 * (t : ℝ) - 1)),
      add_nonneg r₀.property (div_nonneg (by linarith) (by linarith))⟩
    have hr_O' : corkRaySpace M r_t ∈ O' := hVO' (hM (rayNiemytzki r_t))
    cases hpt : corkRaySpace M r_t with
    | neg => exact (corkRaySpace_ne_tip M r_t false hpt).elim
    | pos => exact (corkRaySpace_ne_tip M r_t true hpt).elim
    | point k y =>
      refine ⟨k, y, ?_, ?_⟩
      · rw [hgt]
        simp only [rayTailPath, Path.coe_mk_mk, ht_lt1, ↓reduceDIte]
        change OnePoint.some (copy attach i (corkRaySpace M r_t)) = _
        rw [hpt]; rfl
      · have : copy attach i (corkRaySpace M r_t) ∈ U := hr_O'.1
        rwa [hpt] at this

/-- Concatenating two injective paths to `∞` whose interiors are disjoint yields an injective path
inside an open neighbourhood of `∞`. -/
private theorem exists_arc_in_nhds_infty_of_disjoint {X : Type*} [TopologicalSpace X]
    {V : Set (OnePoint X)} {a b : V}
    (γ₁ : Path (a : OnePoint X) ∞) (γ₂ : Path (b : OnePoint X) ∞)
    (h1_inj : Function.Injective γ₁) (h2_inj : Function.Injective γ₂)
    (h1_mem : ∀ t, γ₁ t ∈ V) (h2_mem : ∀ t, γ₂ t ∈ V)
    (hdisj : ∀ s t : unitInterval, s ≠ 1 → t ≠ 1 → γ₁ s ≠ γ₂ t) :
    ∃ p : Path a b, Function.Injective p := by
  have hinfV : (∞ : OnePoint X) ∈ V := by rw [← γ₁.target]; exact h1_mem 1
  let q₁ : Path a ⟨∞, hinfV⟩ :=
    { toFun := fun t ↦ ⟨γ₁ t, h1_mem t⟩
      continuous_toFun := γ₁.continuous.subtype_mk h1_mem
      source' := Subtype.ext γ₁.source
      target' := Subtype.ext γ₁.target }
  let q₂ : Path b ⟨∞, hinfV⟩ :=
    { toFun := fun t ↦ ⟨γ₂ t, h2_mem t⟩
      continuous_toFun := γ₂.continuous.subtype_mk h2_mem
      source' := Subtype.ext γ₂.source
      target' := Subtype.ext γ₂.target }
  refine ⟨q₁.trans q₂.symm, fun s t hst ↦ ?_⟩
  have hcross : ∀ u v : unitInterval, (u : ℝ) ≤ 1 / 2 → 1 / 2 ≤ (v : ℝ) →
      (q₁.trans q₂.symm) u = (q₁.trans q₂.symm) v → u = v := by
    intro u v hu hv huv
    have hqu : ((q₁.trans q₂.symm) u : OnePoint X) =
        γ₁ ⟨2 * (u : ℝ), by linarith [u.property.1], by linarith⟩ := by
      simp only [Path.trans_apply, hu, ↓reduceDIte, q₁, Path.coe_mk_mk]
    have hqv : ((q₁.trans q₂.symm) v : OnePoint X) =
        γ₂ (unitInterval.symm ⟨2 * (v : ℝ) - 1, by linarith, by linarith [v.property.2]⟩) := by
      by_cases hvh : (v : ℝ) = 1 / 2
      · have h0 : (⟨2 * (v : ℝ) - 1, by linarith, by linarith [v.property.2]⟩ : unitInterval) =
            0 := Subtype.ext (by change 2 * (v : ℝ) - 1 = 0; linarith)
        rw [h0, unitInterval.symm_zero, γ₂.target]
        have hv_le : (v : ℝ) ≤ 1 / 2 := hvh.le
        simp only [Path.trans_apply, hv_le, ↓reduceDIte, q₁, Path.coe_mk_mk]
        have h1 : (⟨2 * (v : ℝ), by linarith [v.property.1], by linarith⟩ : unitInterval) = 1 :=
          Subtype.ext (by change 2 * (v : ℝ) = 1; linarith)
        rw [h1, γ₁.target]
      · have hgt : ¬(v : ℝ) ≤ 1 / 2 := not_le.mpr (lt_of_le_of_ne hv (Ne.symm hvh))
        simp only [Path.trans_apply, hgt, ↓reduceDIte, Path.symm_apply, Function.comp_apply,
          q₂, Path.coe_mk_mk]
    have hEq := congrArg Subtype.val huv
    rw [hqu, hqv] at hEq
    by_cases hu1 : (u : ℝ) = 1 / 2
    · have h1 : (⟨2 * (u : ℝ), by linarith [u.property.1], by linarith⟩ : unitInterval) = 1 :=
        Subtype.ext (by change 2 * (u : ℝ) = 1; linarith)
      rw [h1, γ₁.target] at hEq
      have hsymm1 : unitInterval.symm ⟨2 * (v : ℝ) - 1, by linarith, by linarith [v.property.2]⟩ =
          1 := h2_inj (hEq.symm.trans γ₂.target.symm)
      have hv_val : 1 - (2 * (v : ℝ) - 1) = 1 := congrArg Subtype.val hsymm1
      exact Subtype.ext (by linarith)
    · have hs_ne1 : (⟨2 * (u : ℝ), by linarith [u.property.1], by linarith⟩ : unitInterval) ≠ 1 :=
        fun h ↦ hu1 (by have : 2 * (u : ℝ) = 1 := congrArg Subtype.val h; linarith)
      by_cases hv1 : (v : ℝ) = 1 / 2
      · have h0 : (⟨2 * (v : ℝ) - 1, by linarith, by linarith [v.property.2]⟩ : unitInterval) =
            0 := Subtype.ext (by change 2 * (v : ℝ) - 1 = 0; linarith)
        rw [h0, unitInterval.symm_zero, γ₂.target] at hEq
        exact (hs_ne1 (h1_inj (hEq.trans γ₁.target.symm))).elim
      · have ht_ne1 :
            unitInterval.symm ⟨2 * (v : ℝ) - 1, by linarith, by linarith [v.property.2]⟩ ≠ 1 := by
          intro h
          have : 1 - (2 * (v : ℝ) - 1) = 1 := congrArg Subtype.val h
          exact hv1 (by linarith)
        exact (hdisj _ _ hs_ne1 ht_ne1 hEq).elim
  by_cases hs : (s : ℝ) ≤ 1 / 2 <;> by_cases ht : (t : ℝ) ≤ 1 / 2
  · simp only [Path.trans_apply, hs, ht, ↓reduceDIte] at hst
    have h2 := congrArg Subtype.val (h1_inj (congrArg Subtype.val hst))
    exact Subtype.ext (by linarith)
  · exact hcross s t hs (le_of_not_ge ht) hst
  · exact (hcross t s ht (le_of_not_ge hs) hst.symm).symm
  · simp only [Path.trans_apply, hs, ht, ↓reduceDIte] at hst
    have hsymm_inj : Function.Injective unitInterval.symm :=
      Function.Involutive.injective unitInterval.symm_symm
    have h2 := congrArg Subtype.val (hsymm_inj (h2_inj (congrArg Subtype.val hst)))
    exact Subtype.ext (by linarith)

/-- Every point of `HewittBaseCondensation B` has a corkscrew `.pos` end attached to it. -/
private theorem exists_anchor_baseCondensation {B : Type} (x : HewittBaseCondensation B) :
    ∃ i : B ⊕ ℝ, anchor (pairs B) i true = x :=
  ⟨(pairs B).symm (x.toRaw, x.toRaw), Condensed.ext (by
    change ((pairs B) ((pairs B).symm (x.toRaw, x.toRaw))).1 = x.toRaw
    simp)⟩

end HewittBaseCondensation

open HewittBaseCondensation

/-! ### 1. `OpcHewittCondensedComb`: `OnePoint HewittCondensedComb` -/

/-- The one-point compactification of `HewittCondensedComb`: compact, T₁, non-Hausdorff, strongly
connected, arc connected, and not locally connected. -/
abbrev OpcHewittCondensedComb : Type := OnePoint HewittCondensedComb

namespace OpcHewittCondensedComb

/-- `OpcHewittCondensedComb` is nonempty. -/
theorem nonempty : Nonempty OpcHewittCondensedComb := inferInstance

/-- `OpcHewittCondensedComb` is nontrivial. -/
theorem nontrivial : Nontrivial OpcHewittCondensedComb :=
  ⟨⟨∞, (Classical.arbitrary HewittCondensedComb : OpcHewittCondensedComb),
    (OnePoint.coe_ne_infty _).symm⟩⟩

/-- `OpcHewittCondensedComb` is T₁. -/
theorem t1Space : T1Space OpcHewittCondensedComb :=
  t1Space_onePoint_iff.mpr HewittBaseCondensation.t1Space

/-- `OpcHewittCondensedComb` is compact. -/
theorem compactSpace : CompactSpace OpcHewittCondensedComb := inferInstance

/-- `OpcHewittCondensedComb` is not Hausdorff. -/
theorem not_t2Space : ¬T2Space OpcHewittCondensedComb := by
  intro h
  have hwlc : WeaklyLocallyCompactSpace HewittCondensedComb := (t2Space_onePoint_iff.mp h).2
  let x₀ : HewittCondensedComb := Classical.arbitrary _
  obtain ⟨i, hi⟩ := exists_anchor_baseCondensation x₀
  exact not_weaklyLocallyCompactSpace_of_anchor hi hwlc

/-- `OpcHewittCondensedComb` is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace OpcHewittCondensedComb :=
  stronglyConnectedSpace_onePoint not_compactSpace_condensed

/-- `OpcHewittCondensedComb` is arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace OpcHewittCondensedComb := by
  refine ⟨fun a b hne ↦ ?_⟩
  have hsymm_inj : Function.Injective unitInterval.symm :=
    Function.Involutive.injective unitInterval.symm_symm
  cases a using OnePoint.rec with
  | coe x =>
    cases b using OnePoint.rec with
    | coe y =>
      obtain ⟨p, hp⟩ := HewittCondensedComb.arcConnectedSpace.exists_injective_path x y
        (fun h ↦ hne (congrArg OnePoint.some h))
      exact ⟨p.map OnePoint.continuous_coe, OnePoint.coe_injective.comp hp⟩
    | infty =>
      obtain ⟨i, hi⟩ := exists_anchor_baseCondensation x
      obtain ⟨γ, hγ, _⟩ := exists_arc_to_infty_in_cork isOpen_univ (mem_univ x) hi
      exact ⟨γ, hγ⟩
  | infty =>
    cases b using OnePoint.rec with
    | coe y =>
      obtain ⟨i, hi⟩ := exists_anchor_baseCondensation y
      obtain ⟨γ, hγ, _⟩ := exists_arc_to_infty_in_cork isOpen_univ (mem_univ y) hi
      exact ⟨γ.symm, hγ.comp hsymm_inj⟩
    | infty => exact (hne rfl).elim

/-- `OpcHewittCondensedComb` is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace OpcHewittCondensedComb := fun _ ↦
  HewittCondensedComb.not_locallyConnectedSpace locallyConnectedSpace_of_onePoint

end OpcHewittCondensedComb

/-! ### 2. `OpcHewittCondensedBernsteinCone`: `OnePoint HewittCondensedBernsteinCone` -/

/-- The one-point compactification of `HewittCondensedBernsteinCone`: compact, T₁, non-Hausdorff,
strongly connected, arc connected, locally connected, and not locally path connected. -/
abbrev OpcHewittCondensedBernsteinCone : Type := OnePoint HewittCondensedBernsteinCone

namespace OpcHewittCondensedBernsteinCone

/-- `OpcHewittCondensedBernsteinCone` is nonempty. -/
theorem nonempty : Nonempty OpcHewittCondensedBernsteinCone := inferInstance

/-- `OpcHewittCondensedBernsteinCone` is nontrivial. -/
theorem nontrivial : Nontrivial OpcHewittCondensedBernsteinCone :=
  ⟨⟨∞, (Classical.arbitrary HewittCondensedBernsteinCone : OpcHewittCondensedBernsteinCone),
    (OnePoint.coe_ne_infty _).symm⟩⟩

/-- `OpcHewittCondensedBernsteinCone` is T₁. -/
theorem t1Space : T1Space OpcHewittCondensedBernsteinCone :=
  t1Space_onePoint_iff.mpr HewittBaseCondensation.t1Space

/-- `OpcHewittCondensedBernsteinCone` is compact. -/
theorem compactSpace : CompactSpace OpcHewittCondensedBernsteinCone := inferInstance

/-- `OpcHewittCondensedBernsteinCone` is not Hausdorff. -/
theorem not_t2Space : ¬T2Space OpcHewittCondensedBernsteinCone := by
  intro h
  have hwlc : WeaklyLocallyCompactSpace HewittCondensedBernsteinCone :=
    (t2Space_onePoint_iff.mp h).2
  let x₀ : HewittCondensedBernsteinCone := Classical.arbitrary _
  obtain ⟨i, hi⟩ := exists_anchor_baseCondensation x₀
  exact not_weaklyLocallyCompactSpace_of_anchor hi hwlc

/-- `OpcHewittCondensedBernsteinCone` is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace OpcHewittCondensedBernsteinCone :=
  stronglyConnectedSpace_onePoint not_compactSpace_condensed

/-- `OpcHewittCondensedBernsteinCone` is arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace OpcHewittCondensedBernsteinCone := by
  refine ⟨fun a b hne ↦ ?_⟩
  have hsymm_inj : Function.Injective unitInterval.symm :=
    Function.Involutive.injective unitInterval.symm_symm
  cases a using OnePoint.rec with
  | coe x =>
    cases b using OnePoint.rec with
    | coe y =>
      obtain ⟨p, hp⟩ := HewittCondensedBernsteinCone.arcConnectedSpace.exists_injective_path x y
        (fun h ↦ hne (congrArg OnePoint.some h))
      exact ⟨p.map OnePoint.continuous_coe, OnePoint.coe_injective.comp hp⟩
    | infty =>
      obtain ⟨i, hi⟩ := exists_anchor_baseCondensation x
      obtain ⟨γ, hγ, _⟩ := exists_arc_to_infty_in_cork isOpen_univ (mem_univ x) hi
      exact ⟨γ, hγ⟩
  | infty =>
    cases b using OnePoint.rec with
    | coe y =>
      obtain ⟨i, hi⟩ := exists_anchor_baseCondensation y
      obtain ⟨γ, hγ, _⟩ := exists_arc_to_infty_in_cork isOpen_univ (mem_univ y) hi
      exact ⟨γ.symm, hγ.comp hsymm_inj⟩
    | infty => exact (hne rfl).elim

/-- `OpcHewittCondensedBernsteinCone` is locally connected: every open neighbourhood of `∞` is
path connected (hence connected). -/
theorem locallyConnectedSpace : LocallyConnectedSpace OpcHewittCondensedBernsteinCone := by
  let _ : LocallyConnectedSpace HewittCondensedBernsteinCone :=
    HewittCondensedBernsteinCone.locallyConnectedSpace
  refine locallyConnectedSpace_onePoint
    (ι := {W : Set OpcHewittCondensedBernsteinCone // IsOpen W ∧ ∞ ∈ W})
    (p := fun _ ↦ True) (s := fun W ↦ W.val) ?_ (fun W _ ↦ ?_)
  · refine ⟨fun U ↦ ?_⟩
    rw [mem_nhds_iff]
    constructor
    · rintro ⟨W, hWU, hWo, hinfW⟩
      exact ⟨⟨W, hWo, hinfW⟩, trivial, hWU⟩
    · rintro ⟨⟨W, hWo, hinfW⟩, -, hWU⟩
      exact ⟨W, hWU, hWo, hinfW⟩
  · have hpc : IsPathConnected W.val := by
      refine ⟨∞, W.property.2, fun z hz ↦ ?_⟩
      cases z using OnePoint.rec with
      | infty => exact JoinedIn.refl W.property.2
      | coe x =>
        have hpre : IsOpen (((↑) : HewittCondensedBernsteinCone →
            OpcHewittCondensedBernsteinCone) ⁻¹' W.val) :=
          W.property.1.preimage OnePoint.continuous_coe
        obtain ⟨i, hi⟩ := exists_anchor_baseCondensation x
        obtain ⟨γ, -, hmem⟩ := exists_arc_to_infty_in_cork hpre hz hi
        refine ⟨γ.symm, fun t ↦ ?_⟩
        simp only [Path.symm_apply, Function.comp_apply]
        by_cases ht0 : unitInterval.symm t = 0
        · rw [ht0, γ.source]; exact hz
        · by_cases ht1 : unitInterval.symm t = 1
          · rw [ht1, γ.target]; exact W.property.2
          · obtain ⟨k, y, hEq, hyW⟩ := hmem (unitInterval.symm t) ht0 ht1
            rw [hEq]; exact hyW
    exact hpc.isConnected.isPreconnected

/-- `OpcHewittCondensedBernsteinCone` is not locally path connected. -/
theorem not_locallyPathConnectedSpace :
    ¬LocallyPathConnectedSpace OpcHewittCondensedBernsteinCone := fun _ ↦
  HewittCondensedBernsteinCone.not_locallyPathConnectedSpace locallyPathConnectedSpace_of_onePoint

end OpcHewittCondensedBernsteinCone

/-! ### 3. `OpcHewittStarDoubledCircle`: `OnePoint HewittStarDoubledCircle` -/

/-- The one-point compactification of `HewittStarDoubledCircle`: compact, T₁, non-Hausdorff,
strongly connected, arc connected, locally path connected, and not locally arc connected. -/
abbrev OpcHewittStarDoubledCircle : Type := OnePoint HewittStarDoubledCircle

namespace OpcHewittStarDoubledCircle

private theorem exists_anchor_starDoubledCircle (x : HewittStarDoubledCircle) :
    ∃ i : CircleDoubledSequence ⊕ ℝ, ∃ b : Bool,
      anchor HewittStarDoubledCircle.starAttach i b = x := by
  by_cases hx : x = HewittStarDoubledCircle.anchorPt
  · subst hx
    exact ⟨.inr 0, false, rfl⟩
  · have hne : x.toRaw ≠ .base HewittStarDoubledCircle.anchorBase := fun h ↦ hx (Condensed.ext h)
    let i := HewittStarDoubledCircle.starEnum.symm (0, ⟨x.toRaw, hne⟩)
    refine ⟨i, true, Condensed.ext ?_⟩
    change (HewittStarDoubledCircle.starEnum i).2.val = x.toRaw
    simp [i]

/-- `OpcHewittStarDoubledCircle` is nonempty. -/
theorem nonempty : Nonempty OpcHewittStarDoubledCircle := inferInstance

/-- `OpcHewittStarDoubledCircle` is nontrivial. -/
theorem nontrivial : Nontrivial OpcHewittStarDoubledCircle :=
  ⟨⟨∞, (HewittStarDoubledCircle.anchorPt : OpcHewittStarDoubledCircle),
    (OnePoint.coe_ne_infty _).symm⟩⟩

/-- `OpcHewittStarDoubledCircle` is T₁. -/
theorem t1Space : T1Space OpcHewittStarDoubledCircle :=
  t1Space_onePoint_iff.mpr HewittStarDoubledCircle.t1Space

/-- `OpcHewittStarDoubledCircle` is compact. -/
theorem compactSpace : CompactSpace OpcHewittStarDoubledCircle := inferInstance

/-- `OpcHewittStarDoubledCircle` is not Hausdorff. -/
theorem not_t2Space : ¬T2Space OpcHewittStarDoubledCircle := fun h ↦
  HewittStarDoubledCircle.not_t2Space (t2Space_onePoint_iff.mp h).1

/-- `OpcHewittStarDoubledCircle` is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace OpcHewittStarDoubledCircle := by
  let _ := HewittStarDoubledCircle.stronglyConnectedSpace
  exact stronglyConnectedSpace_onePoint not_compactSpace_condensed

/-- `OpcHewittStarDoubledCircle` is arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace OpcHewittStarDoubledCircle := by
  refine ⟨fun a b hne ↦ ?_⟩
  have hsymm_inj : Function.Injective unitInterval.symm :=
    Function.Involutive.injective unitInterval.symm_symm
  cases a using OnePoint.rec with
  | coe x =>
    cases b using OnePoint.rec with
    | coe y =>
      obtain ⟨p, hp⟩ := HewittStarDoubledCircle.arcConnectedSpace.exists_injective_path x y
        (fun h ↦ hne (congrArg OnePoint.some h))
      exact ⟨p.map OnePoint.continuous_coe, OnePoint.coe_injective.comp hp⟩
    | infty =>
      obtain ⟨i, b, hi⟩ := exists_anchor_starDoubledCircle x
      obtain ⟨γ, hγ, _⟩ := exists_arc_to_infty_in_cork isOpen_univ (mem_univ x) hi
      exact ⟨γ, hγ⟩
  | infty =>
    cases b using OnePoint.rec with
    | coe y =>
      obtain ⟨i, b, hi⟩ := exists_anchor_starDoubledCircle y
      obtain ⟨γ, hγ, _⟩ := exists_arc_to_infty_in_cork isOpen_univ (mem_univ y) hi
      exact ⟨γ.symm, hγ.comp hsymm_inj⟩
    | infty => exact (hne rfl).elim

/-- `OpcHewittStarDoubledCircle` is locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace OpcHewittStarDoubledCircle := by
  let _ := HewittStarDoubledCircle.locallyPathConnectedSpace
  refine locallyPathConnectedSpace_onePoint fun W hWo hinfW ↦ ⟨W, hWo, hinfW, subset_rfl, ?_⟩
  refine ⟨∞, hinfW, fun z hz ↦ ?_⟩
  cases z using OnePoint.rec with
  | infty => exact JoinedIn.refl hinfW
  | coe x =>
    have hpre : IsOpen (((↑) : HewittStarDoubledCircle → OpcHewittStarDoubledCircle) ⁻¹' W) :=
      hWo.preimage OnePoint.continuous_coe
    obtain ⟨i, b, hi⟩ := exists_anchor_starDoubledCircle x
    obtain ⟨γ, -, hmem⟩ := exists_arc_to_infty_in_cork hpre hz hi
    refine ⟨γ.symm, fun t ↦ ?_⟩
    simp only [Path.symm_apply, Function.comp_apply]
    by_cases ht0 : unitInterval.symm t = 0
    · rw [ht0, γ.source]; exact hz
    · by_cases ht1 : unitInterval.symm t = 1
      · rw [ht1, γ.target]; exact hinfW
      · obtain ⟨k, y, hEq, hyW⟩ := hmem (unitInterval.symm t) ht0 ht1
        rw [hEq]; exact hyW

/-- `OpcHewittStarDoubledCircle` is not locally arc connected. -/
theorem not_locallyArcConnectedSpace :
    ¬LocallyArcConnectedSpace OpcHewittStarDoubledCircle := fun _ ↦
  HewittStarDoubledCircle.not_locallyArcConnectedSpace locallyArcConnectedSpace_of_onePoint

end OpcHewittStarDoubledCircle

/-! ### 4. `OpcHewittTelophase`: `OnePoint HewittTelophase` -/

/-- The one-point compactification of `HewittTelophase`: compact, T₁, non-Hausdorff, strongly
connected, path connected, locally arc connected, and not arc connected. -/
abbrev OpcHewittTelophase : Type := OnePoint HewittTelophase

namespace OpcHewittTelophase

open TelophaseBase (proj fromUnitInterval)
open HewittTelophase (starAttach starEnum anchorBase anchorPt)

/-- `OpcHewittTelophase` is nonempty. -/
theorem nonempty : Nonempty OpcHewittTelophase := inferInstance

/-- `OpcHewittTelophase` is nontrivial. -/
theorem nontrivial : Nontrivial OpcHewittTelophase :=
  ⟨⟨∞, (anchorPt : OpcHewittTelophase), (OnePoint.coe_ne_infty _).symm⟩⟩

/-- `OpcHewittTelophase` is T₁. -/
theorem t1Space : T1Space OpcHewittTelophase :=
  t1Space_onePoint_iff.mpr HewittTelophase.t1Space

/-- `OpcHewittTelophase` is compact. -/
theorem compactSpace : CompactSpace OpcHewittTelophase := inferInstance

/-- `OpcHewittTelophase` is not Hausdorff. -/
theorem not_t2Space : ¬T2Space OpcHewittTelophase := fun h ↦
  HewittTelophase.not_t2Space (t2Space_onePoint_iff.mp h).1

/-- `OpcHewittTelophase` is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace OpcHewittTelophase := by
  let _ := HewittTelophase.stronglyConnectedSpace
  exact stronglyConnectedSpace_onePoint not_compactSpace_condensed

/-- `OpcHewittTelophase` is path connected. -/
theorem pathPreconnectedSpace : PathPreconnectedSpace OpcHewittTelophase := by
  have hjoin_inf : Joined (anchorPt : OpcHewittTelophase) ∞ := by
    obtain ⟨γ, -, -⟩ := exists_arc_to_infty_in_cork (attach := starAttach) isOpen_univ
      (mem_univ anchorPt) (i := .inr 0) (b := false) rfl
    exact ⟨γ⟩
  have hjoin (z : OpcHewittTelophase) : Joined z ∞ := by
    cases z using OnePoint.rec with
    | infty => exact Joined.refl ∞
    | coe x =>
      exact ((HewittTelophase.pathPreconnectedSpace.joined x anchorPt).map
        OnePoint.continuous_coe).trans hjoin_inf
  exact ⟨fun a b ↦ (hjoin a).trans (hjoin b).symm⟩

private theorem exists_distinct_cork_anchors {x y : HewittTelophase} (hne : x ≠ y)
    (hxf : x ≠ base starAttach (.origin false)) (hxt : x ≠ base starAttach (.origin true))
    (hyf : y ≠ base starAttach (.origin false)) (hyt : y ≠ base starAttach (.origin true)) :
    ∃ (ix iy : TelophaseBase ⊕ ℝ) (bx by_ : Bool),
      ix ≠ iy ∧ anchor starAttach ix bx = x ∧ anchor starAttach iy by_ = y := by
  by_cases hxa : x = anchorPt
  · subst hxa
    have hya : y ≠ anchorPt := hne.symm
    let iy := starEnum.symm ⟨y.toRaw, fun h ↦ hyf (Condensed.ext h),
      fun h ↦ hyt (Condensed.ext h), fun h ↦ hya (Condensed.ext h)⟩
    have hiy_anch : anchor starAttach iy true = y := Condensed.ext (by
      change (starEnum iy).val = y.toRaw; simp [iy])
    obtain ⟨ix, hix⟩ : ∃ ix : TelophaseBase ⊕ ℝ, ix ≠ iy := by
      by_cases h0 : (Sum.inr (0 : ℝ) : TelophaseBase ⊕ ℝ) = iy
      · exact ⟨.inr 1, fun h ↦ zero_ne_one (Sum.inr.inj (h.trans h0.symm)).symm⟩
      · exact ⟨.inr 0, h0⟩
    exact ⟨ix, iy, false, true, hix, rfl, hiy_anch⟩
  · let ix := starEnum.symm ⟨x.toRaw, fun h ↦ hxf (Condensed.ext h),
      fun h ↦ hxt (Condensed.ext h), fun h ↦ hxa (Condensed.ext h)⟩
    have hix_anch : anchor starAttach ix true = x := Condensed.ext (by
      change (starEnum ix).val = x.toRaw; simp [ix])
    by_cases hya : y = anchorPt
    · subst hya
      obtain ⟨iy, hiy⟩ : ∃ iy : TelophaseBase ⊕ ℝ, iy ≠ ix := by
        by_cases h0 : (Sum.inr (0 : ℝ) : TelophaseBase ⊕ ℝ) = ix
        · exact ⟨.inr 1, fun h ↦ zero_ne_one (Sum.inr.inj (h.trans h0.symm)).symm⟩
        · exact ⟨.inr 0, h0⟩
      exact ⟨ix, iy, true, false, hiy.symm, hix_anch, rfl⟩
    · let iy := starEnum.symm ⟨y.toRaw, fun h ↦ hyf (Condensed.ext h),
        fun h ↦ hyt (Condensed.ext h), fun h ↦ hya (Condensed.ext h)⟩
      have hiy_anch : anchor starAttach iy true = y := Condensed.ext (by
        change (starEnum iy).val = y.toRaw; simp [iy])
      have hixy : ix ≠ iy := fun h ↦
        hne (hix_anch.symm.trans ((congrArg (fun i ↦ anchor starAttach i true) h).trans hiy_anch))
      exact ⟨ix, iy, true, true, hixy, hix_anch, hiy_anch⟩

/-- `OpcHewittTelophase` is locally arc connected: removing the two origins from any open
neighbourhood of `∞` leaves an open arc-connected neighbourhood of `∞`. -/
theorem locallyArcConnectedSpace : LocallyArcConnectedSpace OpcHewittTelophase := by
  let _ := HewittTelophase.locallyArcConnectedSpace
  refine locallyArcConnectedSpace_onePoint fun W hWo hinfW ↦ ?_
  let of : HewittTelophase := base starAttach (.origin false)
  let ot : HewittTelophase := base starAttach (.origin true)
  let V : Set OpcHewittTelophase := W \ {(of : OpcHewittTelophase), (ot : OpcHewittTelophase)}
  have hVo : IsOpen V := by
    let _ : T1Space OpcHewittTelophase := t1Space
    exact hWo.sdiff ((Set.finite_singleton _ |>.insert _).isClosed)
  have hinfV : (∞ : OpcHewittTelophase) ∈ V := by
    refine ⟨hinfW, ?_⟩
    rintro (h | h)
    · exact OnePoint.coe_ne_infty _ h.symm
    · exact OnePoint.coe_ne_infty _ h.symm
  have hVsub : V ⊆ W := sdiff_subset
  have hVpre : IsOpen (((↑) : HewittTelophase → OpcHewittTelophase) ⁻¹' V) :=
    hVo.preimage OnePoint.continuous_coe
  have hVarc : ArcConnectedSpace V := by
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ hne ↦ ?_⟩
    have hne' : a ≠ b := fun h ↦ hne (Subtype.ext h)
    have hsymm_inj : Function.Injective unitInterval.symm :=
      Function.Involutive.injective unitInterval.symm_symm
    cases a using OnePoint.rec with
    | infty =>
      cases b using OnePoint.rec with
      | infty => exact (hne' rfl).elim
      | coe y =>
        have hyf : y ≠ of := fun h ↦ hb.2 (Or.inl (congrArg OnePoint.some h))
        have hyt : y ≠ ot := fun h ↦ hb.2 (Or.inr (congrArg OnePoint.some h))
        obtain ⟨iy, by_, hiy⟩ : ∃ iy by_, anchor starAttach iy by_ = y := by
          by_cases hya : y = anchorPt
          · subst hya; exact ⟨.inr 0, false, rfl⟩
          · let iy := starEnum.symm ⟨y.toRaw, fun h ↦ hyf (Condensed.ext h),
              fun h ↦ hyt (Condensed.ext h), fun h ↦ hya (Condensed.ext h)⟩
            exact ⟨iy, true, Condensed.ext (by change (starEnum iy).val = y.toRaw; simp [iy])⟩
        obtain ⟨γ, hγ_inj, hγ_mem⟩ := exists_arc_to_infty_in_cork hVpre hb hiy
        have hmemV : ∀ t, γ t ∈ V := fun t ↦ by
          by_cases ht0 : t = 0
          · rw [ht0, γ.source]; exact hb
          · by_cases ht1 : t = 1
            · rw [ht1, γ.target]; exact hinfV
            · obtain ⟨k, z, hEq, hzV⟩ := hγ_mem t ht0 ht1
              rw [hEq]; exact hzV
        let q : Path (⟨(y : OpcHewittTelophase), hb⟩ : V) (⟨∞, ha⟩ : V) :=
          { toFun := fun t ↦ ⟨γ t, hmemV t⟩
            continuous_toFun := γ.continuous.subtype_mk hmemV
            source' := Subtype.ext γ.source
            target' := Subtype.ext γ.target }
        exact ⟨q.symm, fun s t hst ↦ hsymm_inj (hγ_inj (congrArg Subtype.val hst))⟩
    | coe x =>
      have hxf : x ≠ of := fun h ↦ ha.2 (Or.inl (congrArg OnePoint.some h))
      have hxt : x ≠ ot := fun h ↦ ha.2 (Or.inr (congrArg OnePoint.some h))
      cases b using OnePoint.rec with
      | infty =>
        obtain ⟨ix, bx, hix⟩ : ∃ ix bx, anchor starAttach ix bx = x := by
          by_cases hxa : x = anchorPt
          · subst hxa; exact ⟨.inr 0, false, rfl⟩
          · let ix := starEnum.symm ⟨x.toRaw, fun h ↦ hxf (Condensed.ext h),
              fun h ↦ hxt (Condensed.ext h), fun h ↦ hxa (Condensed.ext h)⟩
            exact ⟨ix, true, Condensed.ext (by change (starEnum ix).val = x.toRaw; simp [ix])⟩
        obtain ⟨γ, hγ_inj, hγ_mem⟩ := exists_arc_to_infty_in_cork hVpre ha hix
        have hmemV : ∀ t, γ t ∈ V := fun t ↦ by
          by_cases ht0 : t = 0
          · rw [ht0, γ.source]; exact ha
          · by_cases ht1 : t = 1
            · rw [ht1, γ.target]; exact hinfV
            · obtain ⟨k, z, hEq, hzV⟩ := hγ_mem t ht0 ht1
              rw [hEq]; exact hzV
        exact ⟨{
          toFun := fun t ↦ ⟨γ t, hmemV t⟩
          continuous_toFun := γ.continuous.subtype_mk hmemV
          source' := Subtype.ext γ.source
          target' := Subtype.ext γ.target
        }, fun s t hst ↦ hγ_inj (congrArg Subtype.val hst)⟩
      | coe y =>
        have hxy : x ≠ y := fun h ↦ hne' (congrArg OnePoint.some h)
        have hyf : y ≠ of := fun h ↦ hb.2 (Or.inl (congrArg OnePoint.some h))
        have hyt : y ≠ ot := fun h ↦ hb.2 (Or.inr (congrArg OnePoint.some h))
        obtain ⟨ix, iy, bx, by_, hixy, hix, hiy⟩ :=
          exists_distinct_cork_anchors hxy hxf hxt hyf hyt
        obtain ⟨γ₁, h1_inj, h1_mem⟩ :=
          exists_arc_to_infty_in_cork (hVpre.sdiff isClosed_singleton) ⟨ha, hxy⟩ hix
        obtain ⟨γ₂, h2_inj, h2_mem⟩ :=
          exists_arc_to_infty_in_cork (hVpre.sdiff isClosed_singleton) ⟨hb, hxy.symm⟩ hiy
        refine exists_arc_in_nhds_infty_of_disjoint γ₁ γ₂ h1_inj h2_inj ?_ ?_ ?_
        · intro t
          by_cases ht0 : t = 0
          · rw [ht0, γ₁.source]; exact ha
          · by_cases ht1 : t = 1
            · rw [ht1, γ₁.target]; exact hinfV
            · obtain ⟨k, z, hEq, hz⟩ := h1_mem t ht0 ht1
              rw [hEq]; exact hz.1
        · intro t
          by_cases ht0 : t = 0
          · rw [ht0, γ₂.source]; exact hb
          · by_cases ht1 : t = 1
            · rw [ht1, γ₂.target]; exact hinfV
            · obtain ⟨k, z, hEq, hz⟩ := h2_mem t ht0 ht1
              rw [hEq]; exact hz.1
        · intro s t hs1 ht1 hEq
          by_cases hs0 : s = 0
          · rw [hs0, γ₁.source] at hEq
            by_cases ht0 : t = 0
            · rw [ht0, γ₂.source] at hEq; exact hne' hEq
            · obtain ⟨k, z, h2Eq, hz⟩ := h2_mem t ht0 ht1
              rw [h2Eq] at hEq
              exact hz.2 (OnePoint.coe_injective hEq.symm)
          · obtain ⟨k₁, z₁, h1Eq, hz₁⟩ := h1_mem s hs0 hs1
            rw [h1Eq] at hEq
            by_cases ht0 : t = 0
            · rw [ht0, γ₂.source] at hEq
              exact hz₁.2 (OnePoint.coe_injective hEq)
            · obtain ⟨k₂, z₂, h2Eq, _⟩ := h2_mem t ht0 ht1
              rw [h2Eq] at hEq
              have hraw := congrArg Condensed.toRaw (OnePoint.coe_injective hEq)
              exact hixy (RawPoint.cork.inj hraw).1
  exact ⟨V, hVo, hinfV, hVsub, hVarc⟩

/-! #### Cut-point obstruction proving `¬ArcConnectedSpace OpcHewittTelophase` -/

private def starEndTail (b : Bool) : Set BernsteinNiemytzkiCorkscrew.Space :=
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos by intro h; cases h)
  if b then h.choose_spec.choose else h.choose

private theorem isOpen_starEndTail (b : Bool) : IsOpen (starEndTail b) := by
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos by intro h; cases h)
  cases b
  · exact h.choose_spec.choose_spec.1
  · exact h.choose_spec.choose_spec.2.1

private theorem disjoint_starEndTail : Disjoint (starEndTail false) (starEndTail true) := by
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos by intro h; cases h)
  exact h.choose_spec.choose_spec.2.2.2.2

private theorem tip_mem_starEndTail_iff (b c : Bool) : tip c ∈ starEndTail b ↔ c = b := by
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos by intro h; cases h)
  have hneg : tip false ∈ starEndTail false := h.choose_spec.choose_spec.2.2.1
  have hpos : tip true ∈ starEndTail true := h.choose_spec.choose_spec.2.2.2.1
  have hdisj := disjoint_starEndTail
  cases b <;> cases c
  · simp [hneg]
  · simp [disjoint_right.mp hdisj hpos]
  · simp [disjoint_left.mp hdisj hneg]
  · simp [hpos]

private def starTailGrow (V : Set TelophaseBase) : Set HewittTelophase :=
  grow starAttach V (fun _ ↦ ∅) (fun _ c ↦ starEndTail c)

private theorem isOpen_starTailGrow {V : Set TelophaseBase} (hV : IsOpen V) :
    IsOpen (starTailGrow V) :=
  isOpen_grow (fun _ _ ↦ id) (fun _ b c ↦ tip_mem_starEndTail_iff b c)
    hV (fun _ ↦ isOpen_empty) (fun _ c ↦ isOpen_starEndTail c)

private theorem mem_starTailGrow_iff {V : Set TelophaseBase} {x : HewittTelophase} :
    x ∈ starTailGrow V ↔ ∃ b ∈ V, x ∈ starTailGrow {b} := by
  constructor
  · intro hx
    change Reached starAttach V (fun _ ↦ ∅) (fun _ c ↦ starEndTail c) x at hx
    induction hx with
    | baseSeed b hb => exact ⟨b, hb, Reached.baseSeed b rfl⟩
    | corkSeed _ _ _ hy => exact hy.elim
    | child i k y c _ hy ih =>
      obtain ⟨b, hbV, hbr⟩ := ih
      exact ⟨b, hbV, Reached.child i k y c hbr hy⟩
  · rintro ⟨b, hbV, hbr⟩
    exact grow_mono (singleton_subset_iff.mpr hbV) (fun _ ↦ subset_rfl) (fun _ _ ↦ subset_rfl) hbr

private theorem eq_of_mem_starTailGrow_singleton {b₁ b₂ : TelophaseBase} {x : HewittTelophase}
    (h₁ : x ∈ starTailGrow {b₁}) (h₂ : x ∈ starTailGrow {b₂}) : b₁ = b₂ := by
  change Reached starAttach {b₁} (fun _ ↦ ∅) (fun _ c ↦ starEndTail c) x at h₁
  induction h₁ with
  | baseSeed a ha =>
    have ha' : a = b₁ := mem_singleton_iff.mp ha
    subst ha'
    have hmem : a ∈ base starAttach ⁻¹' starTailGrow {b₂} := h₂
    unfold starTailGrow at hmem
    rw [preimage_base_grow] at hmem
    exact hmem
  | corkSeed _ _ _ hy => exact hy.elim
  | child i k y c _ hy ih =>
    have hpre : DoubleJones.Space.point k y ∈ copy starAttach i ⁻¹' starTailGrow {b₂} := h₂
    unfold starTailGrow at hpre
    rw [preimage_copy_grow (fun _ _ ↦ id) (fun _ b c ↦ tip_mem_starEndTail_iff b c)] at hpre
    rcases hpre with hyE | hmem
    · exact hyE.elim
    · simp only [mem_iUnion, exists_prop] at hmem
      obtain ⟨d, hd, hyd⟩ := hmem
      have hcd : c = d := by
        cases c <;> cases d
        · rfl
        · exact (disjoint_left.mp disjoint_starEndTail hy hyd).elim
        · exact (disjoint_left.mp disjoint_starEndTail hyd hy).elim
        · rfl
      subst hcd
      exact ih hd

private theorem starTailGrow_origin_eq_singleton (b : Bool) :
    starTailGrow {TelophaseBase.origin b} = {base starAttach (.origin b)} := by
  ext x
  constructor
  · intro hx
    change Reached starAttach {TelophaseBase.origin b} (fun _ ↦ ∅)
      (fun _ c ↦ starEndTail c) x at hx
    induction hx with
    | baseSeed a ha => rw [mem_singleton_iff.mp ha]; rfl
    | corkSeed _ _ _ hy => exact hy.elim
    | child i k y c _ _ ih =>
      exfalso
      cases c with
      | false =>
        have hEq : base starAttach anchorBase = base starAttach (.origin b) := ih
        have := base_injective hEq
        cases this
      | true =>
        have hEq : (⟨(starEnum i).val⟩ : HewittTelophase) = base starAttach (.origin b) := ih
        have hraw : (starEnum i).val = .base (.origin b) := congrArg Condensed.toRaw hEq
        cases b
        · exact (starEnum i).property.1 hraw
        · exact (starEnum i).property.2.1 hraw
  · rintro rfl
    exact Reached.baseSeed (TelophaseBase.origin b) rfl

private theorem isOpen_starTailGrow_singleton_sdiff {b₀ : TelophaseBase}
    (hb₀ : b₀ ≠ anchorBase) :
    IsOpen (starTailGrow {b₀} \ {base starAttach b₀}) := by
  classical
  rw [isOpen_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · have : base starAttach ⁻¹' (starTailGrow {b₀} \ {base starAttach b₀}) = ∅ := by
      rw [preimage_sdiff]
      unfold starTailGrow
      rw [preimage_base_grow]
      ext a; simp [base_injective.eq_iff]
    rw [this]; exact isOpen_empty
  · have hpre_grow : copy starAttach i ⁻¹' starTailGrow {b₀} =
        if anchor starAttach i true ∈ starTailGrow {b₀} then starEndTail true else ∅ := by
      unfold starTailGrow
      rw [preimage_copy_grow (fun _ _ ↦ id) (fun _ b c ↦ tip_mem_starEndTail_iff b c)]
      have hfalse : anchor starAttach i false ∉ grow starAttach {b₀} (fun _ ↦ ∅)
          (fun _ c ↦ starEndTail c) := by
        intro h
        have hEq : anchorBase ∈ base starAttach ⁻¹' grow starAttach {b₀} (fun _ ↦ ∅)
            (fun _ c ↦ starEndTail c) := h
        rw [preimage_base_grow] at hEq
        exact hb₀ (mem_singleton_iff.mp hEq).symm
      ext t
      simp only [mem_union, mem_empty_iff_false, false_or, mem_iUnion, exists_prop]
      split_ifs with htrue
      · constructor
        · rintro ⟨c, hc, htc⟩
          cases c
          · exact (hfalse hc).elim
          · exact htc
        · intro ht; exact ⟨true, htrue, ht⟩
      · constructor
        · rintro ⟨c, hc, _⟩
          cases c
          · exact (hfalse hc).elim
          · exact (htrue hc).elim
        · exact False.elim
    have hpre_pt : copy starAttach i ⁻¹' {base starAttach b₀} =
        if anchor starAttach i true = base starAttach b₀ then {DoubleJones.Space.pos} else ∅ := by
      ext t
      cases t with
      | neg =>
        simp only [mem_preimage, mem_singleton_iff]
        split_ifs
        · exact ⟨fun hEq ↦ (hb₀ (base_injective hEq).symm).elim, fun h ↦ by cases h⟩
        · exact ⟨fun hEq ↦ (hb₀ (base_injective hEq).symm).elim, False.elim⟩
      | pos =>
        change anchor starAttach i true = base starAttach b₀ ↔ _
        split_ifs with hEq <;> simp [hEq]
      | point k y =>
        simp only [mem_preimage, mem_singleton_iff]
        split_ifs
        · constructor
          · intro hEq; have := congrArg Condensed.toRaw hEq; cases this
          · intro h; cases h
        · constructor
          · intro hEq; have := congrArg Condensed.toRaw hEq; cases this
          · exact False.elim
    rw [preimage_sdiff, hpre_grow, hpre_pt]
    split_ifs
    · exact (isOpen_starEndTail true).sdiff isClosed_singleton
    · exact (isOpen_starEndTail true).sdiff isClosed_empty
    · exact isOpen_empty.sdiff isClosed_singleton
    · exact isOpen_empty.sdiff isClosed_empty

private theorem exists_hit_pos_of_origin_to_gt (b : Bool)
    {γ : unitInterval → OpcHewittTelophase} (hγ_cont : Continuous γ)
    {a c : unitInterval} (hac : a ≤ c)
    (hγ_in : ∀ t ∈ Icc a c,
      γ t ∈ ((↑) : HewittTelophase → OpcHewittTelophase) ''
        starTailGrow {y : TelophaseBase | (proj y : ℝ) < 1 / 2 ∧ y ≠ .origin (!b)})
    {s : Ioc (0 : ℝ) 1} (hs_lt : s.val < 1 / 2)
    {p₁ p₂ : TelophaseBase}
    (hp₁_reach : γ a ∈ ((↑) : HewittTelophase → OpcHewittTelophase) '' starTailGrow {p₁})
    (hp₂_reach : γ c ∈ ((↑) : HewittTelophase → OpcHewittTelophase) '' starTailGrow {p₂})
    (hcross : ((proj p₁ : ℝ) < s.val ∧ s.val < (proj p₂ : ℝ)) ∨
      (s.val < (proj p₁ : ℝ) ∧ (proj p₂ : ℝ) < s.val)) :
    ∃ t ∈ Ioo a c, γ t = (base starAttach (.pos s) : OpcHewittTelophase) := by
  let U_b : Set TelophaseBase := {y | (proj y : ℝ) < 1 / 2 ∧ y ≠ .origin (!b)}
  let L : Set TelophaseBase := {y | (proj y : ℝ) < s.val ∧ y ≠ .origin (!b)}
  let R : Set TelophaseBase := {y | s.val < (proj y : ℝ) ∧ (proj y : ℝ) < 1 / 2}
  have hL_open : IsOpen L :=
    (isOpen_lt (continuous_subtype_val.comp TelophaseBase.continuous_proj) continuous_const).inter
      isOpen_compl_singleton
  have hR_open : IsOpen R :=
    (isOpen_lt continuous_const (continuous_subtype_val.comp TelophaseBase.continuous_proj)).inter
      (isOpen_lt (continuous_subtype_val.comp TelophaseBase.continuous_proj) continuous_const)
  have hs_ne_anchor : TelophaseBase.pos s ≠ anchorBase := fun hEq ↦ by
    have : s.val = 1 := congrArg Subtype.val (TelophaseBase.pos.inj hEq)
    linarith
  let coeMap : HewittTelophase → OpcHewittTelophase := (↑)
  let O_L : Set OpcHewittTelophase := coeMap '' starTailGrow L
  let O_R : Set OpcHewittTelophase := coeMap '' starTailGrow R
  let O_C : Set OpcHewittTelophase :=
    coeMap '' (starTailGrow {.pos s} \ {base starAttach (.pos s)})
  have hOL_open : IsOpen O_L :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_starTailGrow hL_open)
  have hOR_open : IsOpen O_R :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_starTailGrow hR_open)
  have hOC_open : IsOpen O_C :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_starTailGrow_singleton_sdiff hs_ne_anchor)
  by_contra hno
  push Not at hno
  obtain ⟨xa, hxa_r, hxa_eq⟩ := hp₁_reach
  obtain ⟨xc, hxc_r, hxc_eq⟩ := hp₂_reach
  have hp₁U : p₁ ∈ U_b := by
    obtain ⟨x, hx, hxe⟩ := hγ_in a (left_mem_Icc.mpr hac)
    have hxx : xa = x := OnePoint.coe_injective (hxa_eq.trans hxe.symm)
    obtain ⟨q, hqU, hqr⟩ := mem_starTailGrow_iff.mp (hxx ▸ hx)
    exact (eq_of_mem_starTailGrow_singleton hxa_r hqr) ▸ hqU
  have hp₂U : p₂ ∈ U_b := by
    obtain ⟨x, hx, hxe⟩ := hγ_in c (right_mem_Icc.mpr hac)
    have hxx : xc = x := OnePoint.coe_injective (hxc_eq.trans hxe.symm)
    obtain ⟨q, hqU, hqr⟩ := mem_starTailGrow_iff.mp (hxx ▸ hx)
    exact (eq_of_mem_starTailGrow_singleton hxc_r hqr) ▸ hqU
  have hne_all : ∀ t ∈ Icc a c, γ t ≠ (base starAttach (.pos s) : OpcHewittTelophase) := by
    intro t ht hEq
    have hta : t ≠ a := by
      intro h; subst h
      have hx_eq : xa = base starAttach (.pos s) := OnePoint.coe_injective (hxa_eq.trans hEq)
      have heq := eq_of_mem_starTailGrow_singleton hxa_r (hx_eq ▸ Reached.baseSeed _ rfl)
      have : (proj p₁ : ℝ) = s.val := by simp [heq, proj]
      rcases hcross with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have htc : t ≠ c := by
      intro h; subst h
      have hx_eq : xc = base starAttach (.pos s) := OnePoint.coe_injective (hxc_eq.trans hEq)
      have heq := eq_of_mem_starTailGrow_singleton hxc_r (hx_eq ▸ Reached.baseSeed _ rfl)
      have : (proj p₂ : ℝ) = s.val := by simp [heq, proj]
      rcases hcross with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
    exact hno t ⟨lt_of_le_of_ne ht.1 hta.symm, lt_of_le_of_ne ht.2 htc⟩ hEq
  have hpart : ∀ t ∈ Icc a c, γ t ∈ O_L ∨ γ t ∈ O_R ∪ O_C := by
    intro t ht
    obtain ⟨x, hx, hxe⟩ := hγ_in t ht
    obtain ⟨q, hqU, hqr⟩ := mem_starTailGrow_iff.mp hx
    rcases lt_trichotomy (proj q : ℝ) s.val with hlt | heq | hgt
    · exact Or.inl ⟨x, mem_starTailGrow_iff.mpr ⟨q, ⟨hlt, hqU.2⟩, hqr⟩, hxe⟩
    · right; right
      have hq_eq : q = .pos s := by
        cases q with
        | origin _ => exact (s.property.1.ne heq).elim
        | pos u => exact congrArg TelophaseBase.pos (Subtype.ext heq)
      exact ⟨x, ⟨hq_eq ▸ hqr, fun h ↦ hne_all t ht (hxe.symm.trans (congrArg coeMap h))⟩, hxe⟩
    · exact Or.inr (Or.inl ⟨x, mem_starTailGrow_iff.mpr ⟨q, ⟨hgt, hqU.1⟩, hqr⟩, hxe⟩)
  have hdisj : Disjoint (γ ⁻¹' O_L) (γ ⁻¹' (O_R ∪ O_C)) := by
    rw [Set.disjoint_left]
    intro t ⟨x₁, hx₁, hx₁e⟩ htRC
    obtain ⟨q₁, hq₁, hr₁⟩ := mem_starTailGrow_iff.mp hx₁
    rcases htRC with ⟨x₂, hx₂, hx₂e⟩ | ⟨x₂, hx₂, hx₂e⟩
    · have hxx : x₁ = x₂ := OnePoint.coe_injective (hx₁e.trans hx₂e.symm)
      obtain ⟨q₂, hq₂, hr₂⟩ := mem_starTailGrow_iff.mp (hxx ▸ hx₂)
      have heq := eq_of_mem_starTailGrow_singleton hr₁ hr₂
      subst heq; linarith [hq₁.1, hq₂.1]
    · have hxx : x₁ = x₂ := OnePoint.coe_injective (hx₁e.trans hx₂e.symm)
      have heq := eq_of_mem_starTailGrow_singleton hr₁ (hxx ▸ hx₂.1)
      subst heq; exact lt_irrefl s.val hq₁.1
  have hne1 : (Icc a c ∩ γ ⁻¹' O_L).Nonempty := by
    rcases hcross with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ⟨a, left_mem_Icc.mpr hac, xa,
        mem_starTailGrow_iff.mpr ⟨p₁, ⟨h1, hp₁U.2⟩, hxa_r⟩, hxa_eq⟩
    · exact ⟨c, right_mem_Icc.mpr hac, xc,
        mem_starTailGrow_iff.mpr ⟨p₂, ⟨h2, hp₂U.2⟩, hxc_r⟩, hxc_eq⟩
  have hne2 : (Icc a c ∩ γ ⁻¹' (O_R ∪ O_C)).Nonempty := by
    rcases hcross with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact ⟨c, right_mem_Icc.mpr hac, Or.inl ⟨xc,
        mem_starTailGrow_iff.mpr ⟨p₂, ⟨h2, hp₂U.1⟩, hxc_r⟩, hxc_eq⟩⟩
    · exact ⟨a, left_mem_Icc.mpr hac, Or.inl ⟨xa,
        mem_starTailGrow_iff.mpr ⟨p₁, ⟨h1, hp₁U.1⟩, hxa_r⟩, hxa_eq⟩⟩
  obtain ⟨t, -, ht1, ht2⟩ := isPreconnected_Icc (a := a) (b := c)
    (γ ⁻¹' O_L) (γ ⁻¹' (O_R ∪ O_C))
    (hOL_open.preimage hγ_cont) ((hOR_open.union hOC_open).preimage hγ_cont)
    (fun t ht ↦ hpart t ht) hne1 hne2
  exact hdisj.le_bot ⟨ht1, ht2⟩

/-- `OpcHewittTelophase` is not arc connected: no injective path joins the two origins. -/
theorem not_arcConnectedSpace : ¬ArcConnectedSpace OpcHewittTelophase := by
  intro hArc
  have hne : (base starAttach (.origin false) : OpcHewittTelophase) ≠
      (base starAttach (.origin true) : OpcHewittTelophase) := fun h ↦ by
    have := base_injective (OnePoint.coe_injective h)
    cases this
  obtain ⟨γ, hγ_inj⟩ := hArc.exists_injective_path _ _ hne
  let U_f : Set TelophaseBase := {y | (proj y : ℝ) < 1 / 2 ∧ y ≠ .origin true}
  let U_t : Set TelophaseBase := {y | (proj y : ℝ) < 1 / 2 ∧ y ≠ .origin false}
  have hUf_open : IsOpen U_f :=
    (isOpen_lt (continuous_subtype_val.comp TelophaseBase.continuous_proj) continuous_const).inter
      isOpen_compl_singleton
  have hUt_open : IsOpen U_t :=
    (isOpen_lt (continuous_subtype_val.comp TelophaseBase.continuous_proj) continuous_const).inter
      isOpen_compl_singleton
  let coeMap : HewittTelophase → OpcHewittTelophase := (↑)
  let W_f : Set OpcHewittTelophase := coeMap '' starTailGrow U_f
  let W_t : Set OpcHewittTelophase := coeMap '' starTailGrow U_t
  have hWf_open : IsOpen W_f :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_starTailGrow hUf_open)
  have hWt_open : IsOpen W_t :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_starTailGrow hUt_open)
  have h0Wf : (0 : unitInterval) ∈ γ ⁻¹' W_f := by
    rw [mem_preimage, γ.source]
    exact ⟨_, Reached.baseSeed (.origin false) ⟨by norm_num [proj], fun h ↦ by cases h⟩, rfl⟩
  have h1Wt : (1 : unitInterval) ∈ γ ⁻¹' W_t := by
    rw [mem_preimage, γ.target]
    exact ⟨_, Reached.baseSeed (.origin true) ⟨by norm_num [proj], fun h ↦ by cases h⟩, rfl⟩
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp (hWf_open.preimage γ.continuous) 0 h0Wf
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.mp (hWt_open.preimage γ.continuous) 1 h1Wt
  let d₁ : ℝ := min (ε₁ / 2) (1 / 4)
  let d₂ : ℝ := min (ε₂ / 2) (1 / 4)
  have hd₁_pos : 0 < d₁ := lt_min (half_pos hε₁) (by norm_num)
  have hd₂_pos : 0 < d₂ := lt_min (half_pos hε₂) (by norm_num)
  have hd₁_le : d₁ ≤ 1 / 4 := min_le_right _ _
  have hd₂_le : d₂ ≤ 1 / 4 := min_le_right _ _
  let t₁ : unitInterval := ⟨d₁, hd₁_pos.le, by linarith⟩
  let t₂ : unitInterval := ⟨1 - d₂, by linarith, by linarith⟩
  have hIcc₁ : ∀ t ∈ Icc (0 : unitInterval) t₁, γ t ∈ W_f := fun t ht ↦ by
    apply hball₁
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
    rw [h0, sub_zero, abs_of_nonneg t.property.1]
    exact lt_of_le_of_lt ht.2 ((min_le_left _ _).trans_lt (half_lt_self hε₁))
  have hIcc₂ : ∀ t ∈ Icc t₂ (1 : unitInterval), γ t ∈ W_t := fun t ht ↦ by
    apply hball₂
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [h1, abs_of_nonpos (sub_nonpos.mpr t.property.2)]
    have hle : -((t : ℝ) - 1) ≤ d₂ := by linarith [show 1 - d₂ ≤ (t : ℝ) from ht.1]
    exact lt_of_le_of_lt hle ((min_le_left _ _).trans_lt (half_lt_self hε₂))
  obtain ⟨x₁, hx₁, hx₁e⟩ := hIcc₁ t₁ (right_mem_Icc.mpr t₁.property.1)
  obtain ⟨x₂, hx₂, hx₂e⟩ := hIcc₂ t₂ (left_mem_Icc.mpr t₂.property.2)
  obtain ⟨p₁, hp₁U, hp₁r⟩ := mem_starTailGrow_iff.mp hx₁
  obtain ⟨p₂, hp₂U, hp₂r⟩ := mem_starTailGrow_iff.mp hx₂
  have hp₁_pos : 0 < (proj p₁ : ℝ) := by
    cases p₁ with
    | origin c =>
      cases c
      · rw [starTailGrow_origin_eq_singleton false] at hp₁r
        have ht₁0 : t₁ = 0 := hγ_inj (hx₁e.symm.trans ((congrArg coeMap hp₁r).trans γ.source.symm))
        exact (hd₁_pos.ne' (congrArg Subtype.val ht₁0)).elim
      · exact (hp₁U.2 rfl).elim
    | pos u => exact u.property.1
  have hp₂_pos : 0 < (proj p₂ : ℝ) := by
    cases p₂ with
    | origin c =>
      cases c
      · exact (hp₂U.2 rfl).elim
      · rw [starTailGrow_origin_eq_singleton true] at hp₂r
        have ht₂1 : t₂ = 1 := hγ_inj (hx₂e.symm.trans ((congrArg coeMap hp₂r).trans γ.target.symm))
        have hval : 1 - d₂ = 1 := congrArg Subtype.val ht₂1
        linarith
    | pos u => exact u.property.1
  let sval : ℝ := min (proj p₁ : ℝ) (proj p₂ : ℝ) / 2
  have hs_pos : 0 < sval := half_pos (lt_min hp₁_pos hp₂_pos)
  have hs_lt₁ : sval < (proj p₁ : ℝ) :=
    lt_of_lt_of_le (half_lt_self (lt_min hp₁_pos hp₂_pos)) (min_le_left _ _)
  have hs_lt₂ : sval < (proj p₂ : ℝ) :=
    lt_of_lt_of_le (half_lt_self (lt_min hp₁_pos hp₂_pos)) (min_le_right _ _)
  have hs_half : sval < 1 / 2 := hs_lt₁.trans hp₁U.1
  let s : Ioc (0 : ℝ) 1 := ⟨sval, hs_pos, by linarith⟩
  have h0r : γ 0 ∈ coeMap '' starTailGrow {.origin false} := by
    rw [γ.source]; exact ⟨_, Reached.baseSeed _ rfl, rfl⟩
  have h1r : γ 1 ∈ coeMap '' starTailGrow {.origin true} := by
    rw [γ.target]; exact ⟨_, Reached.baseSeed _ rfl, rfl⟩
  obtain ⟨a₁, ha₁, hγ₁⟩ := exists_hit_pos_of_origin_to_gt false γ.continuous t₁.property.1
    hIcc₁ (s := s) hs_half (p₁ := .origin false) (p₂ := p₁) h0r ⟨x₁, hp₁r, hx₁e⟩
    (Or.inl ⟨by simpa [proj] using hs_pos, hs_lt₁⟩)
  obtain ⟨a₂, ha₂, hγ₂⟩ := exists_hit_pos_of_origin_to_gt true γ.continuous t₂.property.2
    hIcc₂ (s := s) hs_half (p₁ := p₂) (p₂ := .origin true) ⟨x₂, hp₂r, hx₂e⟩ h1r
    (Or.inr ⟨hs_lt₂, by simpa [proj] using hs_pos⟩)
  have ha_lt : a₁ < a₂ := by
    have ht12 : t₁ < t₂ := Subtype.mk_lt_mk.mpr (by linarith)
    exact (ha₁.2.trans ht12).trans ha₂.1
  exact ha_lt.ne (hγ_inj (hγ₁.trans hγ₂.symm))

end OpcHewittTelophase

end TopologyByExample
