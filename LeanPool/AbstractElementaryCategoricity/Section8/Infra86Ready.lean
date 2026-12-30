/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84StripLanguage
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra86PairSystem
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MixedPreserveGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MixedReflectGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma85SmallPair
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra85Core

/-! # Infra86 ready -/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- The common levels and comparison properties used to construct the marked scheme.
The template source is retained so its finite support and pair presentations remain aligned. -/
structure Infra86Ready {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    {DD : DistinguishedData W} (source : Infra84TailData W P DD)
    (R T : Set Cardinal.{u}) : Prop where
  subclass : EligibleSubclass R T
  template_levels : T ⊆ source.source.data.T
  orbit_comparison :
    ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
      (f₂ : MarkedArrow K S W P M₂ N₂),
      M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ < N₁.μ →
      ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
        (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
        ∀ σ : M₁.bIdx ≃ M₂.bIdx,
          PairOrbitEq M₁ M₂ σ t₁ t₂ ↔
          PairOrbitEq N₁ N₂ (f₁.markMap.symm.trans (σ.trans f₂.markMap))
            (fun i => f₁.onY.mapOcc (t₁ i)) (fun i => f₂.onY.mapOcc (t₂ i))
  small_cover :
    ∀ {ν : Cardinal.{u}} (_hν : ν ∈ W.eligible) (M : MarkedPair K S W P),
      ν ∈ T → M.μ ∈ T → ν ≤ M.μ →
      ∀ (s : Set (Occurrence K S (W.asSystem M.hμ M.X)))
        (t : Set (Occurrence K S (W.asSystem M.hμ M.Y))), #s ≤ ν → #t ≤ ν →
        ∃ (N : MarkedPair K S W P) (m : MarkedArrow K S W P N M),
          N.μ = ν ∧ s ⊆ Set.range m.onX.mapOcc ∧ t ⊆ Set.range m.onY.mapOcc
  unions :
    ∀ μ, μ ∈ T → ∀ (I : Type u) [LinearOrder I] [Nonempty I]
      (C : MarkedChain85 W P μ I), C.HasUnion

/-- Forgetting the particular mark-position equivalence is compatible with mixed
comparison. This is the form needed when structural isomorphisms may permute the mark. -/
theorem Infra86Ready.orbit_comparison_exists
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} {source : Infra84TailData W P DD}
    {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
    (M₁ M₂ N₁ N₂ : MarkedPair K S W P)
    (f₁ : MarkedArrow K S W P M₁ N₁) (f₂ : MarkedArrow K S W P M₂ N₂)
    (hM : M₁.μ ∈ T) (hMM : M₁.μ = M₂.μ) (hN : N₁.μ ∈ T)
    (hNN : N₁.μ = N₂.μ) (hMN : M₁.μ < N₁.μ)
    {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
    (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)) (hι : #ι < M₁.μ) :
    (∃ σ : M₁.bIdx ≃ M₂.bIdx, PairOrbitEq M₁ M₂ σ t₁ t₂) ↔
      ∃ τ : N₁.bIdx ≃ N₂.bIdx,
        PairOrbitEq N₁ N₂ τ (fun i => f₁.onY.mapOcc (t₁ i))
          (fun i => f₂.onY.mapOcc (t₂ i)) := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨_, (ready.orbit_comparison M₁ M₂ N₁ N₂ f₁ f₂ hM hMM hN hNN hMN
      t₁ t₂ hι σ).mp hσ⟩
  · rintro ⟨τ, hτ⟩
    let σ := f₁.markMap.trans (τ.trans f₂.markMap.symm)
    refine ⟨σ, (ready.orbit_comparison M₁ M₂ N₁ N₂ f₁ f₂ hM hMM hN hNN hMN
      t₁ t₂ hι σ).mpr ?_⟩
    have heq : f₁.markMap.symm.trans (σ.trans f₂.markMap) = τ := by
      ext i
      simp [σ]
    rw [heq]
    exact hτ

/-- Mixed comparison also holds for doubled lists: the component tags are not
discarded when the entries are read in the upper pair components. -/
theorem Infra86Ready.doubled_orbit_comparison
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} {source : Infra84TailData W P DD}
    {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
    (M₁ M₂ N₁ N₂ : MarkedPair K S W P)
    (f₁ : MarkedArrow K S W P M₁ N₁) (f₂ : MarkedArrow K S W P M₂ N₂)
    (hM : M₁.μ ∈ T) (hMM : M₁.μ = M₂.μ) (hN : N₁.μ ∈ T)
    (hNN : N₁.μ = N₂.μ) (hMN : M₁.μ < N₁.μ)
    {ι : Type u} (xs : ι → Occurrence K S.doubled M₁.asDoubled)
    (ys : ι → Occurrence K S.doubled M₂.asDoubled) (hι : #ι < M₁.μ) :
    DoubledPairOrbitEq M₁ M₂ xs ys ↔
      DoubledPairOrbitEq N₁ N₂ (fun i => f₁.asDoubled.mapOcc (xs i))
        (fun i => f₂.asDoubled.mapOcc (ys i)) := by
  have hcmp := ready.orbit_comparison_exists M₁ M₂ N₁ N₂ f₁ f₂ hM hMM hN hNN hMN
    (fun i => M₁.toUpper (xs i)) (fun i => M₂.toUpper (ys i)) hι
  constructor
  · rintro ⟨htag, horb⟩
    refine ⟨htag, ?_⟩
    simpa only [MarkedArrow.toUpper_map] using hcmp.mp horb
  · rintro ⟨htag, horb⟩
    refine ⟨htag, ?_⟩
    apply hcmp.mpr
    simpa only [MarkedArrow.toUpper_map] using horb

theorem Infra86Ready.canonicalIndex_nonempty
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} {source : Infra84TailData W P DD}
    {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
    (hR : EligibleSubclass W.eligible R) {μ : Cardinal.{u}} (hμ : μ ∈ T) :
    Nonempty μ.ord.ToType := by
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ (hR.1 (ready.subclass.1 hμ))
  rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_ord_toType]
  exact (Cardinal.aleph0_pos.trans_le hinf).ne'

/-- A small object fiber can use this single template value as its representative. -/
noncomputable def Infra86Ready.canonicalPair
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} {source : Infra84TailData W P DD}
    {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
    (hR : EligibleSubclass W.eligible R) {μ : Cardinal.{u}} (hμ : μ ∈ T) :
    MarkedPair K S W P := by
  haveI : Nonempty μ.ord.ToType := ready.canonicalIndex_nonempty hR hμ
  exact source.source.data.val source.source.vertexLS source.source.boundedArity
    source.source.allDominated μ.ord.ToType (by
      rw [Cardinal.mk_ord_toType]
      exact ready.template_levels hμ)

theorem Infra86Ready.canonicalPair_level
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} {source : Infra84TailData W P DD}
    {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
    (hR : EligibleSubclass W.eligible R) {μ : Cardinal.{u}} (hμ : μ ∈ T) :
    (ready.canonicalPair hR hμ).μ = μ := by
  simp [canonicalPair, Template83G.val]

/-- Every marked pair on the selected levels is represented up to marked isomorphism. -/
theorem Infra86Ready.canonicalPair_covers
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} {source : Infra84TailData W P DD}
    {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
    (hR : EligibleSubclass W.eligible R) (M : MarkedPair K S W P) (hM : M.μ ∈ T) :
    ∃ a : MarkedArrow K S W P M (ready.canonicalPair hR hM),
      (∀ v, Function.Bijective (a.onX.onVertex v)) ∧
      ∀ v, Function.Bijective (a.onY.onVertex v) :=
  source.presentIso M (ready.canonicalPair hR hM) (ready.template_levels hM)
    (ready.canonicalPair_level hR hM).symm

/-- The initial ordinals form a coherent system under cardinal inequalities. -/
noncomputable def infra86OrdEmbed {μ ν : Cardinal.{u}} (h : μ ≤ ν) :
    μ.ord.ToType ↪o ν.ord.ToType :=
  OrderEmbedding.ofStrictMono
    (fun x => Ordinal.ToType.mk
      ⟨x.toOrd.val, x.toOrd.property.trans_le (Cardinal.ord_le_ord.mpr h)⟩)
    (fun _ _ hxy => (Ordinal.ToType.mk (o := ν.ord)).strictMono
      ((Ordinal.ToType.mk (o := μ.ord)).symm.strictMono hxy))

theorem infra_86_ordEmbed_refl (μ : Cardinal.{u}) :
    infra86OrdEmbed (le_refl μ) = (OrderIso.refl μ.ord.ToType).toOrderEmbedding := by
  apply RelEmbedding.ext
  intro x
  change Ordinal.ToType.mk ⟨x.toOrd.val, _⟩ = x
  have hx : (⟨x.toOrd.val, _⟩ : Set.Iio μ.ord) = x.toOrd := Subtype.ext rfl
  rw [hx]
  exact Ordinal.ToType.mk.apply_symm_apply x

theorem infra_86_ordEmbed_trans {μ ν ρ : Cardinal.{u}} (hμν : μ ≤ ν) (hνρ : ν ≤ ρ) :
    (infra86OrdEmbed hμν).trans (infra86OrdEmbed hνρ) =
      infra86OrdEmbed (hμν.trans hνρ) := by
  apply RelEmbedding.ext
  intro x
  apply (Ordinal.ToType.mk (o := ρ.ord)).symm.injective
  apply Subtype.ext
  change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk
    ⟨(Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨x.toOrd.val, _⟩)).val, _⟩)).val =
      (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨x.toOrd.val, _⟩)).val
  simp

/-- The upward arrow acts as template substitution on both components. -/
theorem Infra86Ready.canonicalPair_orderArrow
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} {source : Infra84TailData W P DD}
    {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
    (hR : EligibleSubclass W.eligible R) (hW : IsWorkingPackage W)
    (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    {μ ν : Cardinal.{u}} [Nonempty μ.ord.ToType] [Nonempty ν.ord.ToType]
    (hμ : μ ∈ T) (hν : ν ∈ T) (hle : μ ≤ ν)
    (hI : #μ.ord.ToType ∈ source.source.data.T)
    (hJ : #ν.ord.ToType ∈ source.source.data.T) :
    ∃ a : MarkedArrow K S W P (ready.canonicalPair hR hμ) (ready.canonicalPair hR hν),
      (∀ v x, a.onX.onVertex v (source.source.data.eX μ.ord.ToType hI v x) =
        source.source.data.eX ν.ord.ToType hJ v
          ((source.source.data.F.onOrder (infra86OrdEmbed hle)).onVertex (Sum.inl v) x)) ∧
      ∀ v x, a.onY.onVertex v (source.source.data.eY μ.ord.ToType hI v x) =
        source.source.data.eY ν.ord.ToType hJ v
          ((source.source.data.F.onOrder (infra86OrdEmbed hle)).onVertex (Sum.inr v) x) := by
  let D := source.toLemma83Data hW harr hiso
  exact D.arrows μ.ord.ToType ν.ord.ToType (infra86OrdEmbed hle) hI hJ

/-- Choose an upward arrow induced by the canonical initial-ordinal embedding. -/
noncomputable def Infra86Ready.canonicalArrow
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} {source : Infra84TailData W P DD}
    {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
    (hR : EligibleSubclass W.eligible R) (hW : IsWorkingPackage W)
    (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    {μ ν : Cardinal.{u}} (hμ : μ ∈ T) (hν : ν ∈ T) (hle : μ ≤ ν) :
    MarkedArrow K S W P (ready.canonicalPair hR hμ) (ready.canonicalPair hR hν) := by
  haveI : Nonempty μ.ord.ToType := ready.canonicalIndex_nonempty hR hμ
  haveI : Nonempty ν.ord.ToType := ready.canonicalIndex_nonempty hR hν
  have hI : #μ.ord.ToType ∈ source.source.data.T := by
    rw [Cardinal.mk_ord_toType]
    exact ready.template_levels hμ
  have hJ : #ν.ord.ToType ∈ source.source.data.T := by
    rw [Cardinal.mk_ord_toType]
    exact ready.template_levels hν
  exact Classical.choose (ready.canonicalPair_orderArrow hR hW harr hiso hμ hν hle hI hJ)

/-- The chosen arrows have the pointwise template-substitution laws. -/
theorem Infra86Ready.canonicalArrow_spec
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} {source : Infra84TailData W P DD}
    {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
    (hR : EligibleSubclass W.eligible R) (hW : IsWorkingPackage W)
    (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    {μ ν : Cardinal.{u}} [Nonempty μ.ord.ToType] [Nonempty ν.ord.ToType]
    (hμ : μ ∈ T) (hν : ν ∈ T) (hle : μ ≤ ν)
    (hI : #μ.ord.ToType ∈ source.source.data.T)
    (hJ : #ν.ord.ToType ∈ source.source.data.T) :
    (∀ v x, (ready.canonicalArrow hR hW harr hiso hμ hν hle).onX.onVertex v
      (source.source.data.eX μ.ord.ToType hI v x) =
        source.source.data.eX ν.ord.ToType hJ v
          ((source.source.data.F.onOrder (infra86OrdEmbed hle)).onVertex (Sum.inl v) x)) ∧
    (∀ v x, (ready.canonicalArrow hR hW harr hiso hμ hν hle).onY.onVertex v
      (source.source.data.eY μ.ord.ToType hI v x) =
        source.source.data.eY ν.ord.ToType hJ v
          ((source.source.data.F.onOrder (infra86OrdEmbed hle)).onVertex (Sum.inr v) x)) := by
  exact Classical.choose_spec (ready.canonicalPair_orderArrow hR hW harr hiso hμ hν hle hI hJ)

/-- The selected arrows compose on the actual doubled-system maps. Their mark
index equivalences need not be definitionally equal. -/
theorem Infra86Ready.canonicalArrow_comp
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} {source : Infra84TailData W P DD}
    {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
    (hR : EligibleSubclass W.eligible R) (hW : IsWorkingPackage W)
    (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    {μ ν ρ : Cardinal.{u}} (hμ : μ ∈ T) (hν : ν ∈ T) (hρ : ρ ∈ T)
    (hμν : μ ≤ ν) (hνρ : ν ≤ ρ) :
    (ready.canonicalArrow hR hW harr hiso hμ hρ (hμν.trans hνρ)).asDoubled =
      SystemArrow.comp (ready.canonicalArrow hR hW harr hiso hμ hν hμν).asDoubled
        (ready.canonicalArrow hR hW harr hiso hν hρ hνρ).asDoubled := by
  have : Nonempty μ.ord.ToType := ready.canonicalIndex_nonempty hR hμ
  have : Nonempty ν.ord.ToType := ready.canonicalIndex_nonempty hR hν
  have : Nonempty ρ.ord.ToType := ready.canonicalIndex_nonempty hR hρ
  have hI : #μ.ord.ToType ∈ source.source.data.T := by
    rw [Cardinal.mk_ord_toType]; exact ready.template_levels hμ
  have hJ : #ν.ord.ToType ∈ source.source.data.T := by
    rw [Cardinal.mk_ord_toType]; exact ready.template_levels hν
  have hL : #ρ.ord.ToType ∈ source.source.data.T := by
    rw [Cardinal.mk_ord_toType]; exact ready.template_levels hρ
  have h1 := ready.canonicalArrow_spec hR hW harr hiso hμ hν hμν hI hJ
  have h2 := ready.canonicalArrow_spec hR hW harr hiso hν hρ hνρ hJ hL
  have h3 := ready.canonicalArrow_spec hR hW harr hiso hμ hρ (hμν.trans hνρ) hI hL
  apply SystemArrow.ext
  intro v
  cases v with
  | inl v =>
    ext y
    obtain ⟨x, rfl⟩ := (source.source.data.eX μ.ord.ToType hI v).surjective y
    change (ready.canonicalArrow hR hW harr hiso hμ hρ _).onX.onVertex v
      (source.source.data.eX μ.ord.ToType hI v x) =
        (ready.canonicalArrow hR hW harr hiso hν hρ _).onX.onVertex v
          ((ready.canonicalArrow hR hW harr hiso hμ hν _).onX.onVertex v
            (source.source.data.eX μ.ord.ToType hI v x))
    rw [h3.1, h1.1, h2.1]
    apply congrArg (source.source.data.eX ρ.ord.ToType hL v)
    have hc := source.source.data.F.onOrder_comp (infra86OrdEmbed hμν)
      (infra86OrdEmbed hνρ) (Sum.inl v) x
    rw [infra_86_ordEmbed_trans] at hc
    exact hc
  | inr v =>
    ext y
    obtain ⟨x, rfl⟩ := (source.source.data.eY μ.ord.ToType hI v).surjective y
    change (ready.canonicalArrow hR hW harr hiso hμ hρ _).onY.onVertex v
      (source.source.data.eY μ.ord.ToType hI v x) =
        (ready.canonicalArrow hR hW harr hiso hν hρ _).onY.onVertex v
          ((ready.canonicalArrow hR hW harr hiso hμ hν _).onY.onVertex v
            (source.source.data.eY μ.ord.ToType hI v x))
    rw [h3.2, h1.2, h2.2]
    apply congrArg (source.source.data.eY ρ.ord.ToType hL v)
    have hc := source.source.data.F.onOrder_comp (infra86OrdEmbed hμν)
      (infra86OrdEmbed hνρ) (Sum.inr v) x
    rw [infra_86_ordEmbed_trans] at hc
    exact hc

theorem Infra86Ready.canonicalArrow_refl
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} {source : Infra84TailData W P DD}
    {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
    (hR : EligibleSubclass W.eligible R) (hW : IsWorkingPackage W)
    (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    {μ : Cardinal.{u}} (hμ : μ ∈ T) :
    (ready.canonicalArrow hR hW harr hiso hμ hμ (le_refl μ)).asDoubled =
      SystemArrow.refl (ready.canonicalPair hR hμ).asDoubled := by
  have : Nonempty μ.ord.ToType := ready.canonicalIndex_nonempty hR hμ
  have hI : #μ.ord.ToType ∈ source.source.data.T := by
    rw [Cardinal.mk_ord_toType]; exact ready.template_levels hμ
  have hs := ready.canonicalArrow_spec hR hW harr hiso hμ hμ (le_refl μ) hI hI
  apply SystemArrow.ext
  intro v
  cases v with
  | inl v =>
    ext y
    obtain ⟨x, rfl⟩ := (source.source.data.eX μ.ord.ToType hI v).surjective y
    change (ready.canonicalArrow hR hW harr hiso hμ hμ _).onX.onVertex v
      (source.source.data.eX μ.ord.ToType hI v x) = _
    rw [hs.1]
    have hid := source.source.data.F.onOrder_id (I := μ.ord.ToType) (Sum.inl v) x
    rw [← infra_86_ordEmbed_refl μ] at hid
    exact congrArg (source.source.data.eX μ.ord.ToType hI v) hid
  | inr v =>
    ext y
    obtain ⟨x, rfl⟩ := (source.source.data.eY μ.ord.ToType hI v).surjective y
    change (ready.canonicalArrow hR hW harr hiso hμ hμ _).onY.onVertex v
      (source.source.data.eY μ.ord.ToType hI v x) = _
    rw [hs.2]
    have hid := source.source.data.F.onOrder_id (I := μ.ord.ToType) (Sum.inr v) x
    rw [← infra_86_ordEmbed_refl μ] at hid
    exact congrArg (source.source.data.eY μ.ord.ToType hI v) hid

/-- Select all 8.6 prerequisites on one eligible subclass, without changing the
8.3 template from which finite support and the marked-pair presentations come. -/
theorem infra_86_ready {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hW : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hfix : DDFixedPres W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ (source : Infra84TailData W P DD) (T : Set Cardinal.{u}), Infra86Ready W P source R T := by
  obtain ⟨source⟩ := infra_84_tail W hW harr hfix hiso hTA hcompIso hElig
  let T0 := source.source.data.T ∩ R
  have h0 : EligibleSubclass W.eligible T0 := source.source.data.hTEligible.inter hR
  obtain ⟨T1, h1, preserve⟩ :=
    infra_82_mixed_preserve_general W P hW harr hiso hTA hcompIso hElig T0 h0
  have h1W : EligibleSubclass W.eligible T1 := h1.trans h0
  obtain ⟨T2, h2, reflect⟩ :=
    infra_82_mixed_reflect_general W P hW harr hiso hTA hcompIso hElig T1 h1W
  have h2W : EligibleSubclass W.eligible T2 := h2.trans h1W
  obtain ⟨T3, h3, cover⟩ :=
    MarkedChain85.RawUnion.infra_85_small_marked_cover hW hTA T2 h2W
  have h3W : EligibleSubclass W.eligible T3 := h3.trans h2W
  obtain ⟨T, hT, union⟩ :=
    infra_85_unions_subclass W P hW harr hfix hiso hTA hcompIso hElig T3 h3W
  have hT3 : T ⊆ T3 := hT.1
  have hT2 : T ⊆ T2 := fun _ hμ => h3.1 (hT3 hμ)
  have hT1 : T ⊆ T1 := fun _ hμ => h2.1 (hT2 hμ)
  have hT0 : T ⊆ T0 := fun _ hμ => h1.1 (hT1 hμ)
  refine ⟨source, T, ⟨⟨fun _ hμ => (hT0 hμ).2, hT.2⟩,
    fun _ hμ => (hT0 hμ).1, ?_, ?_, union⟩⟩
  · intro M₁ M₂ N₁ N₂ f₁ f₂ hM hMM hN hNN hMN ι t₁ t₂ hι σ
    exact ⟨preserve M₁ M₂ N₁ N₂ f₁ f₂ (hT1 hM) hMM (hT1 hN) hNN hMN
        t₁ t₂ hι σ,
      reflect M₁ M₂ N₁ N₂ f₁ f₂ (hT2 hM) hMM (hT2 hN) hNN hMN
        t₁ t₂ hι σ⟩
  · intro ν hν M hνT hMT hle s t hs ht
    exact cover hν M (hT3 hνT) (hT3 hMT) hle s t hs ht

end
end AEC
