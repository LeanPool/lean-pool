/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Order.Compact
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Theorems.ArcConnectedness
public import LeanPool.TopologyByExample.Theorems.OnePointCompletelyNormal

/-!
# The uncountable petal bouquet

Let `Y = Σ _ : OmegaOne, Set.Ioc (0 : ℝ) 1` be the disjoint union of `ω₁` copies of the
half-open interval `(0, 1]`. Each copy is locally compact, Hausdorff, and metrizable (hence
completely normal), so `Y` is locally compact, Hausdorff, and completely normal.

Its one-point compactification `UncountablePetalBouquet := OnePoint Y` is compact, Hausdorff,
completely normal, arc connected, and locally arc connected, but not perfectly normal because
the point at infinity is closed and not a `G_δ` set.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace OnePoint
open scoped unitInterval

namespace TopologyByExample

/-- The disjoint union of `ω₁` copies of the half-open unit interval `(0, 1]`. -/
abbrev PetalBase : Type := Σ _ : OmegaOne, Ioc (0 : ℝ) 1

/-- The uncountable petal bouquet: the one-point compactification of `⨆_{α : ω₁} (0, 1]`. -/
abbrev UncountablePetalBouquet : Type := OnePoint PetalBase

namespace UncountablePetalBouquet

/-! ### Properties of the base space `PetalBase` -/

/-- Inclusion of the `α`-th petal `(0, 1]` into `PetalBase`. -/
def petalMk (α : OmegaOne) (r : Ioc (0 : ℝ) 1) : PetalBase :=
  ⟨α, r⟩

private theorem isOpenEmbedding_petal (α : OmegaOne) :
    IsOpenEmbedding (petalMk α) :=
  @Topology.IsOpenEmbedding.sigmaMk OmegaOne (fun _ ↦ Ioc (0 : ℝ) 1) _ α

private theorem isClosedEmbedding_petal (α : OmegaOne) :
    IsClosedEmbedding (petalMk α) :=
  @Topology.IsClosedEmbedding.sigmaMk OmegaOne (fun _ ↦ Ioc (0 : ℝ) 1) _ α

private theorem isCompact_Ioc_ge {δ : ℝ} (hδ : 0 < δ) :
    IsCompact {r : Ioc (0 : ℝ) 1 | δ ≤ r.val} := by
  by_cases hδ1 : δ ≤ 1
  · let f : Icc δ 1 → Ioc (0 : ℝ) 1 := fun x ↦ ⟨x.val, lt_of_lt_of_le hδ x.property.1, x.property.2⟩
    have hf : Continuous f := continuous_subtype_val.subtype_mk _
    have heq : {r : Ioc (0 : ℝ) 1 | δ ≤ r.val} = range f := by
      ext r
      exact ⟨fun hr ↦ ⟨⟨r.val, hr, r.property.2⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.property.1⟩
    rw [heq]
    exact isCompact_range hf
  · have hemp : {r : Ioc (0 : ℝ) 1 | δ ≤ r.val} = ∅ := by
      ext r
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_le_of_lt r.property.2 (not_le.mp hδ1)
    rw [hemp]
    exact isCompact_empty

/-- `PetalBase` is weakly locally compact: each point `⟨α, r⟩` has the compact neighbourhood
`Sigma.mk α '' {t | r / 2 ≤ t}`. -/
instance instWeaklyLocallyCompactSpacePetalBase : WeaklyLocallyCompactSpace PetalBase where
  exists_compact_mem_nhds x := by
    rcases x with ⟨α, r⟩
    have hr : 0 < r.val := r.property.1
    let K : Set (Ioc (0 : ℝ) 1) := {t | r.val / 2 ≤ t.val}
    have hKcomp : IsCompact K := isCompact_Ioc_ge (half_pos hr)
    let U : Set (Ioc (0 : ℝ) 1) := {t | r.val / 2 < t.val}
    have hUo : IsOpen U := isOpen_Ioi.preimage continuous_subtype_val
    have hrU : r ∈ U := half_lt_self hr
    have hUK : U ⊆ K := fun _ ht ↦ le_of_lt (show r.val / 2 < _ from ht)
    refine ⟨petalMk α '' K, hKcomp.image (isOpenEmbedding_petal α).continuous, ?_⟩
    refine mem_of_superset
      (((isOpenEmbedding_petal α).isOpenMap U hUo).mem_nhds ⟨r, hrU, rfl⟩)
      (image_mono hUK)

/-- `PetalBase` is completely normal, being a disjoint union of metrizable (hence completely normal)
copies of `(0, 1]`. -/
instance instCompletelyNormalSpacePetalBase : CompletelyNormalSpace PetalBase := by
  refine ⟨fun s t hst hts ↦ separatedNhds_iff_disjoint.mp ?_⟩
  have hsep (α : OmegaOne) : ∃ U V : Set (Ioc (0 : ℝ) 1),
      IsOpen U ∧ IsOpen V ∧
      petalMk α ⁻¹' s ⊆ U ∧ petalMk α ⁻¹' t ⊆ V ∧ Disjoint U V := by
    have h1 : Disjoint (closure (petalMk α ⁻¹' s)) (petalMk α ⁻¹' t) :=
      (hst.preimage (petalMk α)).mono_left
        ((isOpenEmbedding_petal α).continuous.closure_preimage_subset s)
    have h2 : Disjoint (petalMk α ⁻¹' s) (closure (petalMk α ⁻¹' t)) :=
      (hts.preimage (petalMk α)).mono_right
        ((isOpenEmbedding_petal α).continuous.closure_preimage_subset t)
    exact separatedNhds_iff_disjoint.mpr (CompletelyNormalSpace.completely_normal h1 h2)
  choose U V hUo hVo hsU htV hUV using hsep
  refine ⟨⋃ α, petalMk α '' U α, ⋃ α, petalMk α '' V α,
    isOpen_iUnion fun α ↦ (isOpenEmbedding_petal α).isOpenMap _ (hUo α),
    isOpen_iUnion fun α ↦ (isOpenEmbedding_petal α).isOpenMap _ (hVo α),
    fun x hx ↦ mem_iUnion.mpr ⟨x.1, x.2, hsU x.1 hx, rfl⟩,
    fun x hx ↦ mem_iUnion.mpr ⟨x.1, x.2, htV x.1 hx, rfl⟩, ?_⟩
  refine disjoint_left.mpr fun x hxU hxV ↦ ?_
  obtain ⟨α, r₁, hr₁, h1⟩ := mem_iUnion.mp hxU
  obtain ⟨β, r₂, hr₂, h2⟩ := mem_iUnion.mp hxV
  have heq : (⟨α, r₁⟩ : PetalBase) = ⟨β, r₂⟩ := h1.trans h2.symm
  cases heq
  exact disjoint_left.mp (hUV α) hr₁ hr₂

/-! ### Basic separation, compactness, and non-perfect-normality -/

/-- The petal point `⟨⊥, 1⟩` in `UncountablePetalBouquet`. -/
def basePoint : UncountablePetalBouquet :=
  OnePoint.some ⟨⊥, ⟨1, zero_lt_one, le_rfl⟩⟩

/-- `UncountablePetalBouquet` is nonempty. -/
theorem nonempty : Nonempty UncountablePetalBouquet := ⟨∞⟩

/-- `UncountablePetalBouquet` is nontrivial. -/
theorem nontrivial : Nontrivial UncountablePetalBouquet :=
  ⟨⟨∞, basePoint, (OnePoint.coe_ne_infty _).symm⟩⟩

/-- `UncountablePetalBouquet` is compact. -/
theorem compactSpace : CompactSpace UncountablePetalBouquet := inferInstance

/-- `UncountablePetalBouquet` is Hausdorff. -/
theorem t2Space : T2Space UncountablePetalBouquet := inferInstance

/-- `UncountablePetalBouquet` is completely normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace UncountablePetalBouquet :=
  completelyNormalSpace_onePoint

/-- Every compact subset of `PetalBase` meets only finitely many petals. -/
theorem finite_fst_image_of_isCompact {K : Set PetalBase} (hK : IsCompact K) :
    (Sigma.fst '' K).Finite := by
  have hcov : K ⊆ ⋃ α : OmegaOne, range (petalMk α) := fun x _ ↦
    mem_iUnion.mpr ⟨x.1, x.2, rfl⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun α ↦ range (petalMk α))
    (fun α ↦ (isOpenEmbedding_petal α).isOpen_range) hcov
  refine s.finite_toSet.subset ?_
  rintro α ⟨x, hxK, rfl⟩
  obtain ⟨β, hβs, r, hr⟩ := mem_iUnion₂.mp (hs hxK)
  have hβα : β = x.1 := congrArg Sigma.fst hr
  exact hβα ▸ hβs

/-- `UncountablePetalBouquet` is not perfectly normal: `{∞}` is closed and not `G_δ`. -/
theorem not_perfectlyNormalSpace : ¬PerfectlyNormalSpace UncountablePetalBouquet := by
  intro hPN
  have hcl : IsClosed ({∞} : Set UncountablePetalBouquet) := isClosed_singleton
  obtain ⟨U, hUo, hUeq⟩ := isGδ_iff_eq_iInter_nat.mp hcl.isGδ
  have hcomp (n : ℕ) :
      IsCompact ((OnePoint.some : PetalBase → UncountablePetalBouquet) ⁻¹' (U n)ᶜ) := by
    have hinf : (∞ : UncountablePetalBouquet) ∈ U n := by
      have : (∞ : UncountablePetalBouquet) ∈ ⋂ m, U m := hUeq ▸ mem_singleton ∞
      exact mem_iInter.mp this n
    have hUn : IsOpen (U n) := hUo n
    have heq : ((OnePoint.some : PetalBase → UncountablePetalBouquet) ''
        ((OnePoint.some : PetalBase → UncountablePetalBouquet) ⁻¹' (U n)ᶜ))ᶜ = U n := by
      ext x
      cases x using OnePoint.rec with
      | infty => exact ⟨fun _ ↦ hinf, fun _ ↦ OnePoint.infty_notMem_image_coe⟩
      | coe p =>
        exact ⟨fun h ↦ by_contra fun hp ↦ h ⟨p, hp, rfl⟩,
          fun hp ⟨q, hq, hqp⟩ ↦ hq (OnePoint.coe_injective hqp ▸ hp)⟩
    rw [← heq] at hUn
    exact (OnePoint.isOpen_compl_image_coe.mp hUn).2
  let S : Set OmegaOne := ⋃ n : ℕ, Sigma.fst ''
    ((OnePoint.some : PetalBase → UncountablePetalBouquet) ⁻¹' (U n)ᶜ)
  have hSc : S.Countable :=
    countable_iUnion fun n ↦ (finite_fst_image_of_isCompact (hcomp n)).countable
  obtain ⟨β, hβ⟩ := OmegaOne.bddAbove_of_countable hSc
  let α : OmegaOne := Order.succ β
  let p : PetalBase := ⟨α, ⟨1, zero_lt_one, le_rfl⟩⟩
  have hnotmem : (OnePoint.some p : UncountablePetalBouquet) ∉ ⋂ n, U n := by
    rw [← hUeq]
    exact fun h ↦ OnePoint.coe_ne_infty p (mem_singleton_iff.mp h)
  simp only [mem_iInter, not_forall] at hnotmem
  obtain ⟨n, hnp⟩ := hnotmem
  have hαS : α ∈ S := mem_iUnion.mpr ⟨n, p, hnp, rfl⟩
  exact not_lt_of_ge (hβ hαS) (Order.lt_succ β)

/-! ### Basic star neighbourhoods of `∞` -/

/-- The star neighbourhood of `∞` omitting `{r ≥ δ}` on petals in the finite set `F`. -/
def starNbhd (F : Finset OmegaOne) (δ : ℝ) : Set UncountablePetalBouquet :=
  {x | OnePoint.rec True (fun p : PetalBase ↦ p.1 ∉ F ∨ p.2.val < δ) x}

theorem infty_mem_starNbhd (F : Finset OmegaOne) (δ : ℝ) :
    (∞ : UncountablePetalBouquet) ∈ starNbhd F δ := trivial

theorem coe_mem_starNbhd_iff (F : Finset OmegaOne) (δ : ℝ) (p : PetalBase) :
    (OnePoint.some p : UncountablePetalBouquet) ∈ starNbhd F δ ↔ p.1 ∉ F ∨ p.2.val < δ :=
  Iff.rfl

theorem starNbhd_empty_one : starNbhd ∅ 1 = univ := by
  ext x
  cases x using OnePoint.rec with
  | infty => simp [infty_mem_starNbhd]
  | coe p => simp [coe_mem_starNbhd_iff]

/-- Every star neighbourhood `starNbhd F δ` with `0 < δ` is open. -/
theorem isOpen_starNbhd (F : Finset OmegaOne) {δ : ℝ} (hδ : 0 < δ) :
    IsOpen (starNbhd F δ) := by
  let K : Set PetalBase := ⋃ α ∈ (F : Set OmegaOne),
    petalMk α '' {r : Ioc (0 : ℝ) 1 | δ ≤ r.val}
  have hKcl : IsClosed K :=
    F.finite_toSet.isClosed_biUnion fun α _ ↦
      (isClosedEmbedding_petal α).isClosedMap _
        (isClosed_Ici.preimage continuous_subtype_val)
  have hKcomp : IsCompact K :=
    F.finite_toSet.isCompact_biUnion fun α _ ↦
      (isCompact_Ioc_ge hδ).image (isOpenEmbedding_petal α).continuous
  have heq : starNbhd F δ = ((OnePoint.some : PetalBase → UncountablePetalBouquet) '' K)ᶜ := by
    ext x
    cases x using OnePoint.rec with
    | infty =>
      simp only [infty_mem_starNbhd, mem_compl_iff, true_iff]
      exact OnePoint.infty_notMem_image_coe
    | coe p =>
      rw [coe_mem_starNbhd_iff]
      constructor
      · intro hp hmem
        obtain ⟨q, hqK, hqp⟩ := hmem
        have hqeq : q = p := OnePoint.coe_injective hqp
        subst hqeq
        obtain ⟨α, hαF, r, hrδ, hrp⟩ := mem_iUnion₂.mp hqK
        rcases q with ⟨β, s⟩
        cases hrp
        rcases hp with hnotF | hlt
        · exact hnotF hαF
        · exact not_lt_of_ge hrδ hlt
      · intro h
        by_cases hαF : p.1 ∈ F
        · right
          by_contra hge
          refine h ⟨p, mem_iUnion₂.mpr ⟨p.1, hαF, p.2, not_lt.mp hge, rfl⟩, rfl⟩
        · exact Or.inl hαF
  rw [heq]
  exact OnePoint.isOpen_compl_image_coe.mpr ⟨hKcl, hKcomp⟩

/-- Every open neighbourhood of `∞` contains `starNbhd F δ` for some `F` and `0 < δ ≤ 1`. -/
theorem exists_starNbhd_subset {U : Set UncountablePetalBouquet} (hUo : IsOpen U) (hinf : ∞ ∈ U) :
    ∃ (F : Finset OmegaOne) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧ starNbhd F δ ⊆ U := by
  classical
  let K : Set PetalBase := (OnePoint.some : PetalBase → UncountablePetalBouquet) ⁻¹' Uᶜ
  have hKcomp : IsCompact K := by
    have heq : ((OnePoint.some : PetalBase → UncountablePetalBouquet) '' K)ᶜ = U := by
      ext x
      cases x using OnePoint.rec with
      | infty => exact ⟨fun _ ↦ hinf, fun _ ↦ OnePoint.infty_notMem_image_coe⟩
      | coe p =>
        exact ⟨fun h ↦ by_contra fun hp ↦ h ⟨p, hp, rfl⟩,
          fun hp ⟨q, hq, hqp⟩ ↦ hq (OnePoint.coe_injective hqp ▸ hp)⟩
    rw [← heq] at hUo
    exact (OnePoint.isOpen_compl_image_coe.mp hUo).2
  let F : Finset OmegaOne := (finite_fst_image_of_isCompact hKcomp).toFinset
  have hKF : ∀ p ∈ K, p.1 ∈ F := fun p hp ↦
    (Finite.mem_toFinset _).mpr ⟨p, hp, rfl⟩
  have hfiber (α : OmegaOne) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ r : Ioc (0 : ℝ) 1, (⟨α, r⟩ : PetalBase) ∈ K → δ ≤ r.val := by
    let Kα : Set (Ioc (0 : ℝ) 1) := petalMk α ⁻¹' K
    have hKα_comp : IsCompact Kα :=
      (isClosedEmbedding_petal α).isCompact_preimage hKcomp
    let Sα : Set ℝ := Subtype.val '' Kα
    have hSα_comp : IsCompact Sα := hKα_comp.image continuous_subtype_val
    rcases Sα.eq_empty_or_nonempty with hE | hNE
    · refine ⟨1, zero_lt_one, le_rfl, fun r hr ↦ ?_⟩
      have : r.val ∈ Sα := ⟨r, hr, rfl⟩
      rw [hE] at this
      exact this.elim
    · obtain ⟨m, hmS, hmin⟩ := hSα_comp.exists_isMinOn hNE continuousOn_id
      obtain ⟨r₀, -, rfl⟩ := hmS
      exact ⟨r₀.val, r₀.property.1, r₀.property.2, fun r hr ↦ hmin ⟨r, hr, rfl⟩⟩
  choose δf hδpos hδle1 hδmin using hfiber
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · refine ⟨∅, 1, zero_lt_one, le_rfl, fun x _ ↦ ?_⟩
    cases x using OnePoint.rec with
    | infty => exact hinf
    | coe p =>
      by_contra hpU
      have hpF : p.1 ∈ F := hKF p hpU
      rw [hFe] at hpF
      exact Finset.notMem_empty _ hpF
  · let δ : ℝ := F.inf' hFne δf
    have hδp : 0 < δ := (Finset.lt_inf'_iff hFne).mpr fun α _ ↦ hδpos α
    have hδ1 : δ ≤ 1 := by
      obtain ⟨α₀, hα₀⟩ := hFne
      exact (Finset.inf'_le δf hα₀).trans (hδle1 α₀)
    refine ⟨F, δ, hδp, hδ1, fun x hx ↦ ?_⟩
    cases x using OnePoint.rec with
    | infty => exact hinf
    | coe p =>
      by_contra hpU
      have hpF : p.1 ∈ F := hKF p hpU
      rw [coe_mem_starNbhd_iff] at hx
      rcases hx with hnotF | hlt
      · exact hnotF hpF
      · exact not_lt_of_ge ((Finset.inf'_le δf hpF).trans (hδmin p.1 p.2 hpU)) hlt

/-! ### Radial arcs and arc connectedness of star neighbourhoods -/

/-- The radial map from `∞` to `coe ⟨α, r⟩` along petal `α`. -/
def radialFun (α : OmegaOne) (r : Ioc (0 : ℝ) 1) (t : I) : UncountablePetalBouquet :=
  if h : t.val = 0 then ∞
  else OnePoint.some ⟨α, ⟨t.val * r.val,
    mul_pos (lt_of_le_of_ne t.property.1 (Ne.symm h)) r.property.1,
    (mul_le_of_le_one_left r.property.1.le t.property.2).trans r.property.2⟩⟩

theorem radialFun_zero (α : OmegaOne) (r : Ioc (0 : ℝ) 1) :
    radialFun α r 0 = ∞ := by
  simp [radialFun]

theorem radialFun_one (α : OmegaOne) (r : Ioc (0 : ℝ) 1) :
    radialFun α r 1 = OnePoint.some ⟨α, r⟩ := by
  simp [radialFun]

theorem radialFun_injective (α : OmegaOne) (r : Ioc (0 : ℝ) 1) :
    Function.Injective (radialFun α r) := by
  intro t₁ t₂ h
  by_cases h1 : t₁.val = 0 <;> by_cases h2 : t₂.val = 0
  · exact Subtype.ext (h1.trans h2.symm)
  · simp only [radialFun, h1, h2, ↓reduceDIte] at h
    exact (OnePoint.coe_ne_infty _ h.symm).elim
  · simp only [radialFun, h1, h2, ↓reduceDIte] at h
    exact (OnePoint.coe_ne_infty _ h).elim
  · simp only [radialFun, h1, h2, ↓reduceDIte] at h
    have hp := OnePoint.coe_injective h
    have hr := congrArg (fun p : PetalBase ↦ p.2.val) hp
    dsimp only at hr
    exact Subtype.ext (mul_right_cancel₀ r.property.1.ne' hr)

theorem continuous_radialFun (α : OmegaOne) (r : Ioc (0 : ℝ) 1) :
    Continuous (radialFun α r) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases ht₀ : t₀.val = 0
  · rw [ContinuousAt, radialFun, dite_eq_left ht₀]
    intro U hU
    obtain ⟨W, hWU, hWo, hinfW⟩ := mem_nhds_iff.mp hU
    obtain ⟨F, δ, hδpos, -, hsub⟩ := exists_starNbhd_subset hWo hinfW
    let ε : ℝ := δ / r.val
    have hε : 0 < ε := div_pos hδpos r.property.1
    have ht₀mem : t₀ ∈ (Subtype.val : I → ℝ) ⁻¹' Iio ε := by
      change t₀.val < ε
      rw [ht₀]
      exact hε
    change radialFun α r ⁻¹' U ∈ 𝓝 t₀
    refine mem_of_superset ((isOpen_Iio.preimage continuous_subtype_val).mem_nhds ht₀mem)
      fun t ht ↦ hWU (hsub ?_)
    by_cases htz : t.val = 0
    · simp [radialFun, htz, infty_mem_starNbhd]
    · simp only [radialFun, htz, ↓reduceDIte]
      rw [coe_mem_starNbhd_iff]
      right
      exact (lt_div_iff₀ r.property.1).mp ht
  · have hpos : 0 < t₀.val := lt_of_le_of_ne t₀.property.1 (Ne.symm ht₀)
    let S : Set I := {t : I | 0 < t.val}
    have hopen : IsOpen S := isOpen_Ioi.preimage continuous_subtype_val
    let g : S → UncountablePetalBouquet :=
      fun t ↦ OnePoint.some ⟨α, ⟨t.val.val * r.val, mul_pos t.property r.property.1,
        (mul_le_of_le_one_left r.property.1.le t.val.property.2).trans r.property.2⟩⟩
    have hg : Continuous g :=
      OnePoint.continuous_coe.comp (continuous_sigmaMk.comp
        (((continuous_subtype_val.comp continuous_subtype_val).mul continuous_const).subtype_mk _))
    have hcontOn : ContinuousOn (radialFun α r) S := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : S.domRestrict (radialFun α r) = g := by
        funext t
        have hne : t.val.val ≠ 0 := ne_of_gt t.property
        simp [Set.domRestrict, radialFun, hne, g]
      rw [heq]
      exact hg
    exact hcontOn.continuousAt (hopen.mem_nhds hpos)

/-- The radial path from `∞` to `coe ⟨α, r⟩`. -/
def radialPath (α : OmegaOne) (r : Ioc (0 : ℝ) 1) :
    Path (∞ : UncountablePetalBouquet) (OnePoint.some ⟨α, r⟩) where
  toFun := radialFun α r
  continuous_toFun := continuous_radialFun α r
  source' := radialFun_zero α r
  target' := radialFun_one α r

theorem radialPath_mem_starNbhd {F : Finset OmegaOne} {δ : ℝ} {α : OmegaOne} {r : Ioc (0 : ℝ) 1}
    (hr : (OnePoint.some ⟨α, r⟩ : UncountablePetalBouquet) ∈ starNbhd F δ) (t : I) :
    radialPath α r t ∈ starNbhd F δ := by
  change radialFun α r t ∈ starNbhd F δ
  by_cases ht : t.val = 0
  · simp [radialFun, ht, infty_mem_starNbhd]
  · simp only [radialFun, ht, ↓reduceDIte]
    rw [coe_mem_starNbhd_iff] at hr ⊢
    rcases hr with hnotF | hlt
    · exact Or.inl hnotF
    · right
      exact lt_of_le_of_lt (mul_le_of_le_one_left r.property.1.le t.property.2) hlt

/-- Every star neighbourhood `starNbhd F δ` is arc connected. -/
theorem arcConnectedSpace_starNbhd (F : Finset OmegaOne) (δ : ℝ) :
    ArcConnectedSpace (starNbhd F δ) := by
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦ ?_⟩
  have hne : x ≠ y := fun h ↦ hxy (Subtype.ext h)
  suffices h : ∃ p : Path x y, Function.Injective p ∧ ∀ t : I, p t ∈ starNbhd F δ by
    obtain ⟨p, hpinj, hpmem⟩ := h
    refine ⟨{
      toFun := fun t ↦ ⟨p t, hpmem t⟩
      continuous_toFun := p.continuous.subtype_mk hpmem
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }, ?_⟩
    intro t₁ t₂ ht
    exact hpinj (congrArg Subtype.val ht)
  cases x using OnePoint.rec with
  | infty =>
    cases y using OnePoint.rec with
    | infty => exact (hne rfl).elim
    | coe q =>
      exact ⟨radialPath q.1 q.2, radialFun_injective q.1 q.2, radialPath_mem_starNbhd hy⟩
  | coe p =>
    cases y using OnePoint.rec with
    | infty =>
      refine ⟨(radialPath p.1 p.2).symm, ?_, fun t ↦ radialPath_mem_starNbhd hx (σ t)⟩
      exact (radialFun_injective p.1 p.2).comp (fun a b h ↦ by simpa using congrArg σ h)
    | coe q =>
      by_cases hα : p.1 = q.1
      · rcases p with ⟨α, r₁⟩
        rcases q with ⟨β, r₂⟩
        dsimp only at hα
        subst hα
        have hrne : r₁.val ≠ r₂.val := fun h ↦
          hne (congrArg (fun r : Ioc (0 : ℝ) 1 ↦ (OnePoint.some ⟨α, r⟩ : UncountablePetalBouquet))
            (Subtype.ext h))
        let seg (t : I) : Ioc (0 : ℝ) 1 :=
          ⟨(1 - t.val) * r₁.val + t.val * r₂.val,
            by
              have h1 : 0 ≤ 1 - t.val := sub_nonneg.mpr t.property.2
              have h2 : 0 ≤ t.val := t.property.1
              have hpos : 0 < min r₁.val r₂.val := lt_min r₁.property.1 r₂.property.1
              nlinarith [min_le_left r₁.val r₂.val, min_le_right r₁.val r₂.val],
            by
              have h1 : 0 ≤ 1 - t.val := sub_nonneg.mpr t.property.2
              have h2 : 0 ≤ t.val := t.property.1
              nlinarith [r₁.property.2, r₂.property.2]⟩
        have hseg_cont : Continuous seg :=
          (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)).subtype_mk _
        have hseg0 : seg 0 = r₁ := Subtype.ext (by simp [seg])
        have hseg1 : seg 1 = r₂ := Subtype.ext (by simp [seg])
        refine ⟨{
          toFun := fun t ↦ OnePoint.some ⟨α, seg t⟩
          continuous_toFun := OnePoint.continuous_coe.comp (continuous_sigmaMk.comp hseg_cont)
          source' := by rw [hseg0]
          target' := by rw [hseg1] }, ?_, ?_⟩
        · intro t₁ t₂ h
          have heq : (seg t₁).val = (seg t₂).val :=
            congrArg (fun w : PetalBase ↦ w.2.val) (OnePoint.coe_injective h)
          dsimp only [seg] at heq
          have hsub : (t₁.val - t₂.val) * (r₂.val - r₁.val) = 0 := by linarith
          rcases mul_eq_zero.mp hsub with h0 | h0
          · exact Subtype.ext (sub_eq_zero.mp h0)
          · exact (hrne (sub_eq_zero.mp h0).symm).elim
        · intro t
          change (OnePoint.some ⟨α, seg t⟩ : UncountablePetalBouquet) ∈ starNbhd F δ
          rw [coe_mem_starNbhd_iff] at hx hy ⊢
          by_cases hαF : α ∈ F
          · right
            have h1 : r₁.val < δ := hx.resolve_left (not_not.mpr hαF)
            have h2 : r₂.val < δ := hy.resolve_left (not_not.mpr hαF)
            have ht1 : 0 ≤ 1 - t.val := sub_nonneg.mpr t.property.2
            have ht2 : 0 ≤ t.val := t.property.1
            change (1 - t.val) * r₁.val + t.val * r₂.val < δ
            by_cases ht0 : t.val = 0
            · rw [ht0]; linarith
            · have htpos : 0 < t.val := lt_of_le_of_ne ht2 (Ne.symm ht0)
              nlinarith
          · exact Or.inl hαF
      · let path12 := (radialPath p.1 p.2).symm.trans (radialPath q.1 q.2)
        refine ⟨path12, ?_, ?_⟩
        · intro t₁ t₂ heq
          have hhalf (t : I) (ht : t.val < 1 / 2) :
              ∃ r : Ioc (0 : ℝ) 1, path12 t = OnePoint.some ⟨p.1, r⟩ := by
            have hle : t.val ≤ 2⁻¹ := by linarith
            have hsym : (σ (⟨2 * t.val, by linarith [t.property.1], by linarith⟩ : I)).val ≠ 0 := by
              change 1 - 2 * t.val ≠ 0
              linarith
            have heval : path12 t =
                radialFun p.1 p.2 (σ ⟨2 * t.val, by linarith [t.property.1], by linarith⟩) := by
              simp [path12, Path.trans_apply, hle, radialPath]
            rw [heval, radialFun, dite_eq_right hsym]
            exact ⟨_, rfl⟩
          have hhalf2 (t : I) (ht : 1 / 2 < t.val) :
              ∃ r : Ioc (0 : ℝ) 1, path12 t = OnePoint.some ⟨q.1, r⟩ := by
            have hnle : ¬t.val ≤ 2⁻¹ := by linarith
            have hnz : (⟨2 * t.val - 1, by linarith, by linarith [t.property.2]⟩ : I).val ≠ 0 := by
              change 2 * t.val - 1 ≠ 0
              linarith
            have heval : path12 t =
                radialFun q.1 q.2 ⟨2 * t.val - 1, by linarith, by linarith [t.property.2]⟩ := by
              simp [path12, Path.trans_apply, hnle, radialPath]
            rw [heval, radialFun, dite_eq_right hnz]
            exact ⟨_, rfl⟩
          have hat_half (t : I) (ht : t.val = 1 / 2) : path12 t = ∞ := by
            have hle : t.val ≤ 2⁻¹ := by linarith
            have hsym : (σ (⟨2 * t.val, by linarith [t.property.1], by linarith⟩ : I)).val = 0 := by
              change 1 - 2 * t.val = 0
              linarith
            have heval : path12 t = radialFun p.1 p.2
                (σ ⟨2 * t.val, by linarith [t.property.1], by linarith⟩) := by
              simp [path12, Path.trans_apply, hle, radialPath]
            rw [heval, radialFun, dite_eq_left hsym]
          rcases lt_trichotomy t₁.val (1 / 2) with h1 | h1 | h1 <;>
            rcases lt_trichotomy t₂.val (1 / 2) with h2 | h2 | h2
          · have hle1 : t₁.val ≤ 1 / 2 := le_of_lt h1
            have hle2 : t₂.val ≤ 1 / 2 := le_of_lt h2
            simp only [path12, Path.trans_apply, dite_eq_left hle1, dite_eq_left hle2,
              Path.symm_apply] at heq
            have hinj := radialFun_injective p.1 p.2 heq
            have hval := congrArg (fun s : I ↦ s.val) hinj
            change 1 - 2 * t₁.val = 1 - 2 * t₂.val at hval
            exact Subtype.ext (by linarith)
          · obtain ⟨r, hr⟩ := hhalf t₁ h1
            rw [hr, hat_half t₂ h2] at heq
            exact (OnePoint.coe_ne_infty _ heq).elim
          · obtain ⟨r₁, hr₁⟩ := hhalf t₁ h1
            obtain ⟨r₂, hr₂⟩ := hhalf2 t₂ h2
            rw [hr₁, hr₂] at heq
            have hpq : (⟨p.1, r₁⟩ : PetalBase) = ⟨q.1, r₂⟩ := OnePoint.coe_injective heq
            exact (hα (by injection hpq)).elim
          · obtain ⟨r, hr⟩ := hhalf t₂ h2
            rw [hat_half t₁ h1, hr] at heq
            exact (OnePoint.coe_ne_infty _ heq.symm).elim
          · exact Subtype.ext (h1.trans h2.symm)
          · obtain ⟨r, hr⟩ := hhalf2 t₂ h2
            rw [hat_half t₁ h1, hr] at heq
            exact (OnePoint.coe_ne_infty _ heq.symm).elim
          · obtain ⟨r₁, hr₁⟩ := hhalf2 t₁ h1
            obtain ⟨r₂, hr₂⟩ := hhalf t₂ h2
            rw [hr₁, hr₂] at heq
            have hpq : (⟨q.1, r₁⟩ : PetalBase) = ⟨p.1, r₂⟩ := OnePoint.coe_injective heq
            have hqp : q.1 = p.1 := by injection hpq
            exact (hα hqp.symm).elim
          · obtain ⟨r, hr⟩ := hhalf2 t₁ h1
            rw [hr, hat_half t₂ h2] at heq
            exact (OnePoint.coe_ne_infty _ heq).elim
          · have hn1 : ¬t₁.val ≤ 1 / 2 := not_le.mpr h1
            have hn2 : ¬t₂.val ≤ 1 / 2 := not_le.mpr h2
            simp only [path12, Path.trans_apply, dite_eq_right hn1, dite_eq_right hn2] at heq
            have hinj := radialFun_injective q.1 q.2 heq
            have hval := congrArg (fun s : I ↦ s.val) hinj
            change 2 * t₁.val - 1 = 2 * t₂.val - 1 at hval
            exact Subtype.ext (by linarith)
        · intro t
          by_cases hle : t.val ≤ 1 / 2
          · simp only [path12, Path.trans_apply, dite_eq_left hle, Path.symm_apply]
            exact radialPath_mem_starNbhd hx _
          · simp only [path12, Path.trans_apply, dite_eq_right hle]
            exact radialPath_mem_starNbhd hy _

/-- `UncountablePetalBouquet` is arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace UncountablePetalBouquet := by
  have h := arcConnectedSpace_starNbhd ∅ 1
  rw [starNbhd_empty_one] at h
  exact (Homeomorph.arcConnectedSpace_iff (Homeomorph.Set.univ UncountablePetalBouquet)).mp h

/-- `UncountablePetalBouquet` is locally arc connected. -/
theorem locallyArcConnectedSpace : LocallyArcConnectedSpace UncountablePetalBouquet := by
  refine ⟨fun x U hUo hxU ↦ ?_⟩
  cases x using OnePoint.rec with
  | infty =>
    obtain ⟨F, δ, hδpos, -, hsub⟩ := exists_starNbhd_subset hUo hxU
    exact ⟨starNbhd F δ, isOpen_starNbhd F hδpos, infty_mem_starNbhd F δ, hsub,
      arcConnectedSpace_starNbhd F δ⟩
  | coe p =>
    rcases p with ⟨α, r⟩
    let emb : Ioc (0 : ℝ) 1 → UncountablePetalBouquet :=
      fun s ↦ OnePoint.some ⟨α, s⟩
    have hemb : IsOpenEmbedding emb := OnePoint.isOpenEmbedding_coe.comp (isOpenEmbedding_petal α)
    have hpre : IsOpen (emb ⁻¹' U) := hUo.preimage hemb.continuous
    obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hpre r hxU
    let W : Set (Ioc (0 : ℝ) 1) := Metric.ball r ε
    have hWo : IsOpen W := Metric.isOpen_ball
    have hWarc : ArcConnectedSpace W := by
      refine ⟨fun ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ hne ↦ ?_⟩
      have hne' : s₁.val ≠ s₂.val := fun h ↦ hne (Subtype.ext (Subtype.ext h))
      let seg (t : I) : Ioc (0 : ℝ) 1 :=
        ⟨(1 - t.val) * s₁.val + t.val * s₂.val,
          by
            have h1 : 0 ≤ 1 - t.val := sub_nonneg.mpr t.property.2
            have h2 : 0 ≤ t.val := t.property.1
            have hpos : 0 < min s₁.val s₂.val := lt_min s₁.property.1 s₂.property.1
            nlinarith [min_le_left s₁.val s₂.val, min_le_right s₁.val s₂.val],
          by
            have h1 : 0 ≤ 1 - t.val := sub_nonneg.mpr t.property.2
            have h2 : 0 ≤ t.val := t.property.1
            nlinarith [s₁.property.2, s₂.property.2]⟩
      have hmem (t : I) : seg t ∈ W := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hs₁ hs₂ ⊢
        have h1 : 0 ≤ 1 - t.val := sub_nonneg.mpr t.property.2
        have h2 : 0 ≤ t.val := t.property.1
        rw [abs_lt] at hs₁ hs₂ ⊢
        have hval : (seg t).val - r.val =
            (1 - t.val) * (s₁.val - r.val) + t.val * (s₂.val - r.val) := by
          dsimp only [seg]
          ring
        rw [hval]
        by_cases ht0 : t.val = 0
        · rw [ht0]; simpa using hs₁
        · have htpos : 0 < t.val := lt_of_le_of_ne h2 (Ne.symm ht0)
          constructor <;> nlinarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2]
      have hseg_cont : Continuous (fun t : I ↦ (⟨seg t, hmem t⟩ : W)) :=
        ((((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)).subtype_mk _).subtype_mk _
      refine ⟨{
        toFun := fun t ↦ ⟨seg t, hmem t⟩
        continuous_toFun := hseg_cont
        source' := by apply Subtype.ext; apply Subtype.ext; simp [seg]
        target' := by apply Subtype.ext; apply Subtype.ext; simp [seg] }, ?_⟩
      intro t₁ t₂ h
      have heq : (seg t₁).val = (seg t₂).val := congrArg (fun w : W ↦ w.val.val) h
      dsimp only [seg] at heq
      have hsub : (t₁.val - t₂.val) * (s₂.val - s₁.val) = 0 := by linarith
      rcases mul_eq_zero.mp hsub with h0 | h0
      · exact Subtype.ext (sub_eq_zero.mp h0)
      · exact (hne' (sub_eq_zero.mp h0).symm).elim
    refine ⟨emb '' W, hemb.isOpenMap W hWo, ⟨r, Metric.mem_ball_self hεpos, rfl⟩,
      image_subset_iff.mpr hball, ?_⟩
    exact (Homeomorph.arcConnectedSpace_iff (hemb.homeomorphImage W)).mp hWarc

end UncountablePetalBouquet

end TopologyByExample
