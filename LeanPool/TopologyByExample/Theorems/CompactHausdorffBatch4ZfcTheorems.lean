/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Zorn
public import Mathlib.Topology.CantorBendixson
public import Mathlib.Topology.NatEmbedding
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffClasses
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffCore
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffRadialCorsonTheorems
public import LeanPool.TopologyByExample.Theorems.SuccessorCardinalStages

/-!
# Batch 4 ZFC implication theorems for Compact Hausdorff spaces

This file proves five ZFC structural theorems for compact Hausdorff, scattered, sequential,
zero-dimensional metrizable, sequentially compact, and radial spaces:

* `scattered_weightAtMostContinuum_cardAtMostContinuum`: every scattered space of weight at most
  `𝔠` has cardinality at most `𝔠`.
* `t2_sequential_weightAtMostContinuum_cardAtMostContinuum`: every Hausdorff sequential space of
  weight at most `𝔠` has cardinality at most `𝔠`.
* `compact_t2_metrizable_zeroDimensional_linearlyOrderable`: every zero-dimensional compact
  metrizable space is linearly orderable (via a continuous Cantor-ternary injection into `ℝ`).
* `compact_t2_seqCompact_ccc_weightAtMostContinuum` (Šapirovskii): every compact Hausdorff
  sequentially compact space with the countable chain condition has weight at most `𝔠` (via a
  direct Šapirovskii splitting proof producing an independent family of disjoint closed pairs of
  size `𝔠⁺` whenever every point has local `π`-character exceeding `𝔠`).
* `compact_t2_radial_ccc_cardAtMostContinuum` (Arhangel'skii–Šapirovskii): every compact
  Hausdorff radial space with the countable chain condition has cardinality at most `𝔠`.

This file was written by Gemini (Google's AI model) working under the direction of David R.
MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology Cardinal TopologicalSpace Function Order
open TopologyByExample.CardinalFunctions.SuccessorStages
open scoped Ordinal

namespace TopologyByExample.CompactHausdorff

universe u

/-! ### 1. Scattered + weight at most `𝔠` implies cardinality at most `𝔠` -/

private theorem antitone_iteratedDerivedSet_univ {X : Type u} [TopologicalSpace X]
    {α β : Ordinal.{u}} (hαβ : α ≤ β) :
    iteratedDerivedSet (Set.univ : Set X) β ⊆ iteratedDerivedSet (Set.univ : Set X) α := by
  induction β using Ordinal.limitRecOn with
  | zero =>
    rw [nonpos_iff_eq_zero.1 hαβ]
  | add_one γ ih =>
    rcases hαβ.lt_or_eq with hlt | rfl
    · rw [iteratedDerivedSet_succ]
      exact inter_subset_right.trans (ih (Order.lt_succ_iff.1 hlt))
    · exact Subset.rfl
  | limit β hβ _ =>
    rcases hαβ.lt_or_eq with hlt | rfl
    · rw [iteratedDerivedSet_limit hβ]
      exact iInter₂_subset α hlt
    · exact Subset.rfl

private theorem exists_iteratedDerivedSet_eq_empty_of_scattered {X : Type u} [TopologicalSpace X]
    [hS : ScatteredSpace X] :
    ∃ β : Ordinal.{u}, iteratedDerivedSet (Set.univ : Set X) β = ∅ := by
  classical
  by_contra h
  push Not at h
  let Idx := Stage (#X)
  have : IsWellOrder Idx (· < ·) := ⟨⟩
  let ordOf : Idx → Ordinal.{u} := fun a ↦ Ordinal.typein ((· < ·) : Idx → Idx → Prop) a
  have hord_mono : StrictMono ordOf := fun a b hab ↦
    (Ordinal.typein_lt_typein ((· < ·) : Idx → Idx → Prop)).2 hab
  have hpick : ∀ a : Idx, ∃ x ∈ iteratedDerivedSet (Set.univ : Set X) (ordOf a),
      x ∉ iteratedDerivedSet (Set.univ : Set X) (ordOf a + 1) := by
    intro a
    have hne : (iteratedDerivedSet (Set.univ : Set X) (ordOf a)).Nonempty := h (ordOf a)
    obtain ⟨x, hxD, U, hUnhds, hUsub⟩ := (scatteredSpace_iff_exists_isolated.1 hS) _ hne
    refine ⟨x, hxD, fun hxsucc ↦ ?_⟩
    rw [iteratedDerivedSet_succ] at hxsucc
    obtain ⟨y, ⟨hyU, hyD⟩, hyx⟩ := (accPt_iff_nhds.1 hxsucc.1) U hUnhds
    exact hyx (mem_singleton_iff.1 (hUsub ⟨hyU, hyD⟩))
  choose p hp_mem hp_not using hpick
  have hp_inj : Injective p := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exfalso
      have hle : ordOf a + 1 ≤ ordOf b := Order.add_one_le_of_lt (hord_mono hlt)
      have hb_in : p b ∈ iteratedDerivedSet (Set.univ : Set X) (ordOf a + 1) :=
        antitone_iteratedDerivedSet_univ hle (hp_mem b)
      exact hp_not a (hab ▸ hb_in)
    · rfl
    · exfalso
      have hle : ordOf b + 1 ≤ ordOf a := Order.add_one_le_of_lt (hord_mono hgt)
      have ha_in : p a ∈ iteratedDerivedSet (Set.univ : Set X) (ordOf b + 1) :=
        antitone_iteratedDerivedSet_univ hle (hp_mem a)
      exact hp_not b (hab.symm ▸ ha_in)
  have hle : succ #X ≤ #X := by
    rw [← cardinal_stage (#X)]
    exact Cardinal.mk_le_of_injective hp_inj
  exact (lt_succ #X).not_ge hle

/-- Every scattered space of weight at most `𝔠` has cardinality at most `𝔠`. -/
theorem scattered_weightAtMostContinuum_cardAtMostContinuum {X : Type u} [TopologicalSpace X]
    [ScatteredSpace X] [hw : WeightAtMostContinuum X] :
    #X ≤ 𝔠 := by
  classical
  obtain ⟨ℬ, hℬ, hℬcard⟩ := hw.out
  obtain ⟨β₀, hβ₀⟩ := exists_iteratedDerivedSet_eq_empty_of_scattered (X := X)
  have hrk : ∀ x : X, ∃ α : Ordinal.{u},
      x ∈ iteratedDerivedSet (Set.univ : Set X) α ∧
      x ∉ iteratedDerivedSet (Set.univ : Set X) (α + 1) := by
    intro x
    let S : Set Ordinal.{u} := {γ : Ordinal.{u} | x ∉ iteratedDerivedSet (Set.univ : Set X) (γ + 1)}
    have hSne : S.Nonempty := ⟨β₀, fun hx ↦ by
      have hx' := antitone_iteratedDerivedSet_univ (Order.le_succ β₀) hx
      rw [hβ₀] at hx'
      exact hx'⟩
    let α : Ordinal.{u} := sInf S
    have hnot : x ∉ iteratedDerivedSet (Set.univ : Set X) (α + 1) := csInf_mem hSne
    have hmem : x ∈ iteratedDerivedSet (Set.univ : Set X) α := by
      have hlt_mem : ∀ γ < α, x ∈ iteratedDerivedSet (Set.univ : Set X) (γ + 1) := by
        intro γ hγ
        by_contra hγnot
        exact not_lt_of_ge (csInf_le' hγnot) hγ
      suffices ∀ β : Ordinal.{u},
          (∀ γ < β, x ∈ iteratedDerivedSet (Set.univ : Set X) (γ + 1)) →
          x ∈ iteratedDerivedSet (Set.univ : Set X) β from this α hlt_mem
      intro β
      induction β using Ordinal.limitRecOn with
      | zero =>
        intro _
        rw [iteratedDerivedSet_zero]
        exact mem_univ x
      | add_one δ _ =>
        intro h
        exact h δ (Order.lt_succ δ)
      | limit o ho _ =>
        intro h
        rw [iteratedDerivedSet_limit ho]
        refine mem_iInter₂.2 fun δ hδ ↦ ?_
        exact antitone_iteratedDerivedSet_univ (Order.le_succ δ) (h δ hδ)
    exact ⟨α, hmem, hnot⟩
  choose rk hrk_mem hrk_not using hrk
  have hpickB : ∀ x : X, ∃ B ∈ ℬ, x ∈ B ∧
      ∀ y : X, y ∈ B → y ∈ iteratedDerivedSet (Set.univ : Set X) (rk x) → y = x := by
    intro x
    have hnotacc : ¬ AccPt x (𝓟 (iteratedDerivedSet (Set.univ : Set X) (rk x))) := by
      intro hacc
      apply hrk_not x
      rw [iteratedDerivedSet_succ]
      exact ⟨hacc, hrk_mem x⟩
    rw [accPt_iff_nhds] at hnotacc
    push Not at hnotacc
    rcases hnotacc with ⟨V, hVnhds, hV⟩
    obtain ⟨B, hBℬ, hxB, hBV⟩ := hℬ.mem_nhds_iff.1 hVnhds
    exact ⟨B, hBℬ, hxB, fun y hyB hyD ↦ hV y ⟨hBV hyB, hyD⟩⟩
  choose B hBℬ hxB hBiso using hpickB
  let φ : X → ℬ := fun x ↦ ⟨B x, hBℬ x⟩
  have hφ_inj : Injective φ := by
    intro x y hxy
    have hBeq : B x = B y := congrArg Subtype.val hxy
    rcases le_total (rk x) (rk y) with hle | hle
    · have hyD : y ∈ iteratedDerivedSet (Set.univ : Set X) (rk x) :=
        antitone_iteratedDerivedSet_univ hle (hrk_mem y)
      exact (hBiso x y (hBeq ▸ hxB y) hyD).symm
    · have hxD : x ∈ iteratedDerivedSet (Set.univ : Set X) (rk y) :=
        antitone_iteratedDerivedSet_univ hle (hrk_mem x)
      exact hBiso y x (hBeq.symm ▸ hxB x) hxD
  exact (Cardinal.mk_le_of_injective hφ_inj).trans hℬcard

/-! ### 2. Hausdorff sequential + weight at most `𝔠` implies cardinality at most `𝔠` -/

/-- One sequential-closure step: adjoin all limits of sequences in `S`. -/
private def seqStep {X : Type u} [TopologicalSpace X] (S : Set X) : Set X :=
  S ∪ {x : X | ∃ u : ℕ → X, (∀ n, u n ∈ S) ∧ Tendsto u atTop (𝓝 x)}

private theorem card_seqStep_le_continuum {X : Type u} [TopologicalSpace X] [T2Space X]
    {S : Set X} (hScard : #S ≤ 𝔠) : #(seqStep S) ≤ 𝔠 := by
  classical
  let L : Set X := {x : X | ∃ u : ℕ → X, (∀ n, u n ∈ S) ∧ Tendsto u atTop (𝓝 x)}
  have hchoose : ∀ x : L, ∃ u : ℕ → S, Tendsto (fun n ↦ (u n).val) atTop (𝓝 x.val) := by
    intro x
    rcases x.property with ⟨u, huS, hut⟩
    exact ⟨fun n ↦ ⟨u n, huS n⟩, hut⟩
  choose u hu using hchoose
  let φ : L → (ULift.{u} ℕ → S) := fun x n ↦ u x n.down
  have hφ_inj : Injective φ := by
    intro x₁ x₂ h
    apply Subtype.ext
    have hfun : (fun n ↦ (u x₁ n).val) = (fun n ↦ (u x₂ n).val) :=
      funext fun n ↦ congrArg Subtype.val (congrFun h (ULift.up n))
    exact tendsto_nhds_unique (hu x₁) (hfun ▸ hu x₂)
  have hnat : #(ULift.{u} ℕ) = (ℵ₀ : Cardinal.{u}) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
  have hLcard : #L ≤ 𝔠 := by
    calc
      #L ≤ #(ULift.{u} ℕ → S) := Cardinal.mk_le_of_injective hφ_inj
      _ = #S ^ #(ULift.{u} ℕ) := by rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
      _ = #S ^ (ℵ₀ : Cardinal.{u}) := by rw [hnat]
      _ ≤ 𝔠 ^ (ℵ₀ : Cardinal.{u}) := Cardinal.power_le_power_right hScard
      _ = (2 ^ (ℵ₀ : Cardinal.{u})) ^ (ℵ₀ : Cardinal.{u}) := by rw [Cardinal.two_power_aleph0]
      _ = 2 ^ ((ℵ₀ : Cardinal.{u}) * ℵ₀) := by rw [← Cardinal.power_mul]
      _ = 2 ^ (ℵ₀ : Cardinal.{u}) := by rw [Cardinal.mul_eq_self le_rfl]
      _ = 𝔠 := Cardinal.two_power_aleph0
  calc
    #(seqStep S) ≤ #S + #L := Cardinal.mk_union_le S L
    _ ≤ 𝔠 + 𝔠 := add_le_add hScard hLcard
    _ = 𝔠 := Cardinal.add_eq_self Cardinal.aleph0_lt_continuum.le

/-- Every Hausdorff sequential space of weight at most `𝔠` has cardinality at most `𝔠`. -/
theorem t2_sequential_weightAtMostContinuum_cardAtMostContinuum {X : Type u} [TopologicalSpace X]
    [T2Space X] [SequentialSpace X] [hw : WeightAtMostContinuum X] :
    #X ≤ 𝔠 := by
  classical
  obtain ⟨ℬ, hℬ, hℬcard⟩ := hw.out
  let Bne := {U : ℬ // U.val.Nonempty}
  let D₀ : Set X := range fun U : Bne ↦ U.property.some
  have hD₀_card : #D₀ ≤ 𝔠 :=
    (Cardinal.mk_range_le.trans (Cardinal.mk_subtype_le _)).trans hℬcard
  have hD₀_dense : Dense D₀ := by
    rw [dense_iff_inter_open]
    intro O hOo hOne
    obtain ⟨x, hxO⟩ := hOne
    obtain ⟨U, hUℬ, hxU, hUO⟩ := hℬ.exists_subset_of_mem_open hxO hOo
    let Ub : Bne := ⟨⟨U, hUℬ⟩, ⟨x, hxU⟩⟩
    exact ⟨Ub.property.some, hUO Ub.property.some_mem, ⟨Ub, rfl⟩⟩
  let D : OmegaOne → Set X :=
    wellFounded_lt.fix fun α rec ↦ seqStep (D₀ ∪ ⋃ β : Iio α, rec β.val β.property)
  have hD_eq : ∀ α : OmegaOne, D α = seqStep (D₀ ∪ ⋃ β : Iio α, D β.val) := fun α ↦ by
    dsimp only [D]
    rw [WellFounded.fix_eq]
  have hD_card : ∀ α : OmegaOne, #(D α) ≤ 𝔠 := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      rw [hD_eq α]
      have hIio : Cardinal.lift.{u, 0} #(Iio α) ≤ (ℵ₀ : Cardinal.{u}) := by
        have h0 : #(Iio α) ≤ (ℵ₀ : Cardinal.{0}) :=
          Cardinal.le_aleph0_iff_set_countable.2 (OmegaOne.countable_Iio α)
        simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{u, 0}.2 h0
      have hU_card : #(⋃ β : Iio α, D β.val) ≤ 𝔠 := by
        let g : (Σ β : ULift.{u, 0} (Iio α), D β.down.val) → ⋃ β : Iio α, D β.val :=
          fun p ↦ ⟨p.2.val, mem_iUnion.2 ⟨p.1.down, p.2.property⟩⟩
        have hsurj : Surjective g := by
          rintro ⟨x, hx⟩
          rcases mem_iUnion.1 hx with ⟨β, hβ⟩
          exact ⟨⟨ULift.up β, ⟨x, hβ⟩⟩, rfl⟩
        calc
          #(⋃ β : Iio α, D β.val) ≤ #(Σ β : ULift.{u, 0} (Iio α), D β.down.val) :=
            Cardinal.mk_le_of_surjective hsurj
          _ = Cardinal.sum (fun β : ULift.{u, 0} (Iio α) ↦ #(D β.down.val)) := Cardinal.mk_sigma _
          _ ≤ Cardinal.sum (fun _ : ULift.{u, 0} (Iio α) ↦ (𝔠 : Cardinal.{u})) :=
            Cardinal.sum_le_sum _ _ fun β ↦ ih β.down.val β.down.property
          _ = Cardinal.lift.{u, 0} #(Iio α) * 𝔠 := by
            rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift]
          _ ≤ 𝔠 * 𝔠 := mul_le_mul' (hIio.trans Cardinal.aleph0_lt_continuum.le) le_rfl
          _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le
      refine card_seqStep_le_continuum ?_
      calc
        #((D₀ ∪ ⋃ β : Iio α, D β.val : Set X)) ≤ #D₀ + #(⋃ β : Iio α, D β.val) :=
          Cardinal.mk_union_le _ _
        _ ≤ 𝔠 + 𝔠 := add_le_add hD₀_card hU_card
        _ = 𝔠 := Cardinal.add_eq_self Cardinal.aleph0_lt_continuum.le
  let S : Set X := ⋃ α : OmegaOne, D α
  have hΩ₁ : Cardinal.lift.{u, 0} #OmegaOne ≤ (𝔠 : Cardinal.{u}) := by
    have h0 : #OmegaOne ≤ (𝔠 : Cardinal.{0}) := by
      have hmk : #OmegaOne = Cardinal.aleph 1 := by
        change #(ω₁ : Ordinal.{0}).ToType = _
        rw [Cardinal.mk_toType, Ordinal.card_omega]
      rw [hmk]
      exact Cardinal.aleph_one_le_continuum
    have h1 := Cardinal.lift_le.{u, 0}.2 h0
    rwa [Cardinal.lift_continuum] at h1
  have hScard : #S ≤ 𝔠 := by
    let g : (Σ α : ULift.{u, 0} OmegaOne, D α.down) → S :=
      fun p ↦ ⟨p.2.val, mem_iUnion.2 ⟨p.1.down, p.2.property⟩⟩
    have hsurj : Surjective g := by
      rintro ⟨x, hx⟩
      rcases mem_iUnion.1 hx with ⟨α, hα⟩
      exact ⟨⟨ULift.up α, ⟨x, hα⟩⟩, rfl⟩
    calc
      #S ≤ #(Σ α : ULift.{u, 0} OmegaOne, D α.down) := Cardinal.mk_le_of_surjective hsurj
      _ = Cardinal.sum (fun α : ULift.{u, 0} OmegaOne ↦ #(D α.down)) := Cardinal.mk_sigma _
      _ ≤ Cardinal.sum (fun _ : ULift.{u, 0} OmegaOne ↦ (𝔠 : Cardinal.{u})) :=
        Cardinal.sum_le_sum _ _ fun α ↦ hD_card α.down
      _ = Cardinal.lift.{u, 0} #OmegaOne * 𝔠 := by
        rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift]
      _ ≤ 𝔠 * 𝔠 := mul_le_mul' hΩ₁ le_rfl
      _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le
  have hS_seqClosed : IsSeqClosed S := by
    intro u x huS hux
    have hidx : ∀ n : ℕ, ∃ α : OmegaOne, u n ∈ D α := fun n ↦ mem_iUnion.1 (huS n)
    choose α hα using hidx
    obtain ⟨m, hm⟩ := OmegaOne.bddAbove_of_countable (countable_range α)
    obtain ⟨γ, hγ⟩ := exists_gt m
    refine mem_iUnion.2 ⟨γ, ?_⟩
    rw [hD_eq γ]
    right
    refine ⟨u, fun n ↦ Or.inr (mem_iUnion.2 ⟨⟨α n, lt_of_le_of_lt (hm ⟨n, rfl⟩) hγ⟩, hα n⟩), hux⟩
  have hS_closed : IsClosed S := hS_seqClosed.isClosed
  have hD₀S : D₀ ⊆ S := by
    let α₀ : OmegaOne := Classical.arbitrary OmegaOne
    intro x hx
    refine mem_iUnion.2 ⟨α₀, ?_⟩
    rw [hD_eq α₀]
    exact Or.inl (Or.inl hx)
  have hS_univ : S = Set.univ :=
    Subset.antisymm (subset_univ _) (hD₀_dense.closure_eq ▸ closure_minimal hD₀S hS_closed)
  simpa only [hS_univ, Cardinal.mk_univ] using hScard

/-! ### 3. Zero-dimensional compact metrizable spaces are linearly orderable -/

/-- A continuous bijection from a compact space onto a Hausdorff space identifies the two
topologies on the underlying set. -/
private theorem topology_eq_of_continuous_id_compact_t2 {X : Type u}
    {t₁ t₂ : TopologicalSpace X} [hK : @CompactSpace X t₁] [hT2 : @T2Space X t₂]
    (hcont : @Continuous X X t₁ t₂ id) : t₁ = t₂ := by
  have hclosed : @IsClosedMap X X t₁ t₂ id :=
    @Continuous.isClosedMap X X t₁ t₂ hK hT2 id hcont
  ext U
  constructor
  · intro hU₁
    have hcompl : @IsClosed X t₁ Uᶜ := @IsOpen.isClosed_compl X t₁ U hU₁
    have hcompl₂ : @IsClosed X t₂ (id '' Uᶜ) := hclosed Uᶜ hcompl
    rw [image_id] at hcompl₂
    simpa only [compl_compl] using @IsClosed.isOpen_compl X t₂ Uᶜ hcompl₂
  · intro hU₂
    exact @Continuous.isOpen_preimage X X t₁ t₂ id hcont U hU₂

/-- Every zero-dimensional compact metrizable space is linearly orderable: a countable separating
clopen family induces a continuous Cantor-ternary injection into `ℝ`, whose pulled-back linear
order generates the original topology. -/
theorem compact_t2_metrizable_zeroDimensional_linearlyOrderable {X : Type u}
    [tOrig : TopologicalSpace X] [hK : CompactSpace X] [MetrizableSpace X]
    [ZeroDimensionalSpace X] :
    ∃ o : LinearOrder X, @OrderTopology X tOrig o.toPreorder := by
  classical
  have : SecondCountableTopology X := by
    let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
    exact inferInstance
  obtain ⟨ℬ, hℬc, _, hℬ⟩ := exists_countable_basis X
  let 𝒞 : Set (Set X) := {s : Set X | IsClopen s}
  have h𝒞clopen : ∀ {C : Set X}, C ∈ 𝒞 → IsClopen C := fun hC ↦ hC
  have h𝒞 : IsTopologicalBasis 𝒞 :=
    zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.1 (inferInstance : ZeroDimensionalSpace X)
  let pickClopen : ℬ × ℬ → Set X := fun p ↦
    if h : ∃ C ∈ 𝒞, p.1.val ⊆ C ∧ Disjoint C p.2.val then Classical.choose h else ∅
  have hpick_clopen : ∀ p : ℬ × ℬ, IsClopen (pickClopen p) := fun p ↦ by
    dsimp only [pickClopen]
    split_ifs with h
    · exact h𝒞clopen (Classical.choose_spec h).1
    · exact isClopen_empty
  have : Countable ℬ := hℬc.to_subtype
  have : Countable (Option (ℬ × ℬ)) := inferInstance
  obtain ⟨enum, henum⟩ := exists_surjective_nat (Option (ℬ × ℬ))
  let U : ℕ → Set X := fun n ↦
    match enum n with
    | some p => pickClopen p
    | none => ∅
  have hU_clopen : ∀ n : ℕ, IsClopen (U n) := fun n ↦ by
    dsimp only [U]
    cases enum n with
    | none => exact isClopen_empty
    | some p => exact hpick_clopen p
  have hU_sep : ∀ x y : X, x ≠ y → ∃ n : ℕ, x ∈ U n ∧ y ∉ U n := by
    intro x y hxy
    have hx_open : IsOpen ({y}ᶜ : Set X) := isClosed_singleton.isOpen_compl
    obtain ⟨C₀, hC₀𝒞, hxC₀, hC₀sub⟩ := h𝒞.exists_subset_of_mem_open hxy hx_open
    have hyC₀ : y ∈ C₀ᶜ := fun hy ↦ hC₀sub hy rfl
    obtain ⟨B₁, hB₁ℬ, hxB₁, hB₁C₀⟩ :=
      hℬ.exists_subset_of_mem_open hxC₀ (h𝒞clopen hC₀𝒞).isOpen
    obtain ⟨B₂, hB₂ℬ, hyB₂, hB₂C₀c⟩ :=
      hℬ.exists_subset_of_mem_open hyC₀ (h𝒞clopen hC₀𝒞).isClosed.isOpen_compl
    let p : ℬ × ℬ := (⟨B₁, hB₁ℬ⟩, ⟨B₂, hB₂ℬ⟩)
    have hex : ∃ C ∈ 𝒞, p.1.val ⊆ C ∧ Disjoint C p.2.val :=
      ⟨C₀, hC₀𝒞, hB₁C₀, disjoint_left.2 fun z hzC hzB₂ ↦ hB₂C₀c hzB₂ hzC⟩
    obtain ⟨n, hn⟩ := henum (some p)
    have hUn : U n = pickClopen p := by simp [U, hn]
    have hspec := Classical.choose_spec hex
    have hpick_eq : pickClopen p = Classical.choose hex :=
      dite_eq_left_of_eq_true (eq_true hex)
    refine ⟨n, ?_, ?_⟩
    · rw [hUn, hpick_eq]
      exact hspec.2.1 hxB₁
    · rw [hUn, hpick_eq]
      intro hyC
      exact (disjoint_left.1 hspec.2.2) hyC hyB₂
  let g : ℕ → X → ℝ := fun n x ↦ if x ∈ U n then (2 : ℝ) * (1 / 3 : ℝ) ^ (n + 1) else 0
  have hg_cont : ∀ n : ℕ, Continuous (g n) := fun n ↦ by
    rw [continuous_def]
    intro V hVo
    have hEq : g n ⁻¹' V =
        (if (2 : ℝ) * (1 / 3 : ℝ) ^ (n + 1) ∈ V then U n else ∅) ∪
        (if (0 : ℝ) ∈ V then (U n)ᶜ else ∅) := by
      ext x
      by_cases hx : x ∈ U n <;> simp [g, hx]
    rw [hEq]
    refine IsOpen.union ?_ ?_
    · split_ifs
      · exact (hU_clopen n).isOpen
      · exact isOpen_empty
    · split_ifs
      · exact (hU_clopen n).isClosed.isOpen_compl
      · exact isOpen_empty
  have hgeom : Summable (fun n : ℕ ↦ (2 : ℝ) * (1 / 3 : ℝ) ^ (n + 1)) := by
    have h1 : Summable (fun n : ℕ ↦ (1 / 3 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have h2 : Summable (fun n : ℕ ↦ (1 / 3 : ℝ) ^ (n + 1)) := by
      simpa only [pow_succ'] using h1.mul_left (1 / 3 : ℝ)
    exact h2.mul_left 2
  have hg_bound : ∀ (n : ℕ) (x : X), ‖g n x‖ ≤ (2 : ℝ) * (1 / 3 : ℝ) ^ (n + 1) := by
    intro n x
    dsimp only [g]
    split_ifs
    · rw [Real.norm_of_nonneg (by positivity)]
    · rw [norm_zero]; positivity
  let f : X → ℝ := fun x ↦ ∑' n : ℕ, g n x
  have hf_cont : Continuous f := continuous_tsum hg_cont hgeom hg_bound
  have hf_sum : ∀ x : X, Summable (fun n : ℕ ↦ g n x) := fun x ↦
    Summable.of_norm_bounded hgeom (fun n ↦ hg_bound n x)
  have hf_lt_of_first_diff : ∀ {x y : X} {m : ℕ},
      (∀ k < m, (x ∈ U k) ↔ (y ∈ U k)) → x ∈ U m → y ∉ U m → f y < f x := by
    intro x y m hagree hxUm hyUm
    have hx_split := (hf_sum x).sum_add_tsum_nat_add (m + 1)
    have hy_split := (hf_sum y).sum_add_tsum_nat_add (m + 1)
    have hprefix : ∑ k ∈ Finset.range m, g k y = ∑ k ∈ Finset.range m, g k x := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k < m := Finset.mem_range.1 hk
      simp only [g, hagree k hkm]
    have htail_x_nonneg : 0 ≤ ∑' k : ℕ, g (k + (m + 1)) x :=
      tsum_nonneg fun k ↦ by dsimp only [g]; split_ifs <;> positivity
    have htail_y_le :
        (∑' k : ℕ, g (k + (m + 1)) y) ≤ (1 / 3 : ℝ) ^ (m + 1) := by
      have hsum_tail_y : Summable (fun k : ℕ ↦ g (k + (m + 1)) y) :=
        (hf_sum y).comp_injective (add_left_injective (m + 1))
      have hsum_dom : Summable (fun k : ℕ ↦ (2 : ℝ) * (1 / 3 : ℝ) ^ (k + (m + 1) + 1)) :=
        hgeom.comp_injective (add_left_injective (m + 1))
      have hle : (∑' k : ℕ, g (k + (m + 1)) y) ≤
          ∑' k : ℕ, (2 : ℝ) * (1 / 3 : ℝ) ^ (k + (m + 1) + 1) := by
        refine hsum_tail_y.tsum_le_tsum (fun k ↦ ?_) hsum_dom
        dsimp only [g]
        split_ifs
        · exact le_rfl
        · positivity
      have hdom_eq :
          (∑' k : ℕ, (2 : ℝ) * (1 / 3 : ℝ) ^ (k + (m + 1) + 1)) = (1 / 3 : ℝ) ^ (m + 1) := by
        have hfact : ∀ k : ℕ,
            (2 : ℝ) * (1 / 3 : ℝ) ^ (k + (m + 1) + 1) =
              ((2 : ℝ) * (1 / 3 : ℝ) ^ (m + 2)) * (1 / 3 : ℝ) ^ k := fun k ↦ by
          have hexp : k + (m + 1) + 1 = (m + 2) + k := by omega
          rw [hexp, pow_add, mul_assoc]
        simp_rw [hfact]
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        have : (1 / 3 : ℝ) ^ (m + 2) = (1 / 3 : ℝ) ^ (m + 1) * (1 / 3 : ℝ) := pow_succ _ _
        rw [this]
        ring
      linarith
    have hgm_x : g m x = (2 : ℝ) * (1 / 3 : ℝ) ^ (m + 1) := by simp [g, hxUm]
    have hgm_y : g m y = 0 := by simp [g, hyUm]
    have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ (m + 1) := by positivity
    change (∑' n : ℕ, g n y) < ∑' n : ℕ, g n x
    rw [← hx_split, ← hy_split, Finset.sum_range_succ, Finset.sum_range_succ, hprefix,
      hgm_x, hgm_y]
    linarith
  have hf_inj : Injective f := by
    intro x y hfxy
    by_contra hne
    have hex : ∃ n : ℕ, ¬ ((x ∈ U n) ↔ (y ∈ U n)) := by
      obtain ⟨n, hxn, hyn⟩ := hU_sep x y hne
      exact ⟨n, fun h ↦ hyn (h.1 hxn)⟩
    let m : ℕ := Nat.find hex
    have hm_diff : ¬ ((x ∈ U m) ↔ (y ∈ U m)) := Nat.find_spec hex
    have hagree : ∀ k < m, (x ∈ U k) ↔ (y ∈ U k) := fun k hk ↦ by
      by_contra hdiff
      exact Nat.find_min hex hk hdiff
    by_cases hxm : x ∈ U m
    · have hym : y ∉ U m := fun hym ↦ hm_diff ⟨fun _ ↦ hym, fun _ ↦ hxm⟩
      exact ne_of_lt (hf_lt_of_first_diff hagree hxm hym) hfxy.symm
    · have hym : y ∈ U m := by
        by_contra hym
        exact hm_diff ⟨fun h ↦ False.elim (hxm h), fun h ↦ False.elim (hym h)⟩
      exact ne_of_lt (hf_lt_of_first_diff (fun k hk ↦ (hagree k hk).symm) hym hxm) hfxy
  let o : LinearOrder X := LinearOrder.lift' f hf_inj
  let tOrd : TopologicalSpace X := @Preorder.topology X o.toPreorder
  have hOrd : @OrderTopology X tOrd o.toPreorder := ⟨rfl⟩
  have hT2Ord : @T2Space X tOrd := by
    let _ : LinearOrder X := o
    let _ : TopologicalSpace X := tOrd
    have : OrderTopology X := hOrd
    exact inferInstance
  have hcont_id : @Continuous X X tOrig tOrd id := by
    rw [@continuous_generateFrom_iff X X id tOrig]
    rintro _ ⟨a, rfl | rfl⟩
    · exact @Continuous.isOpen_preimage X ℝ tOrig _ f hf_cont (Ioi (f a)) isOpen_Ioi
    · exact @Continuous.isOpen_preimage X ℝ tOrig _ f hf_cont (Iio (f a)) isOpen_Iio
  have htEq : tOrig = tOrd :=
    @topology_eq_of_continuous_id_compact_t2 X tOrig tOrd hK hT2Ord hcont_id
  exact ⟨o, htEq ▸ hOrd⟩

/-! ### 4. Šapirovskii splitting, sequentially compact ccc weight, and radial ccc cardinality -/

section ShapirovskiiRadialCCC

variable {X : Type u} [TopologicalSpace X]

/-- In a ccc space, every union of open sets contains a countable subfamily with dense union. -/
private theorem ccc_exists_countable_dense_subfamily
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable)
    {𝒰 : Set (Set X)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U) :
    ∃ 𝒞 ⊆ 𝒰, 𝒞.Countable ∧ ⋃₀ 𝒰 ⊆ closure (⋃₀ 𝒞) := by
  classical
  let Good : Set (Set X) := {V : Set X | IsOpen V ∧ V.Nonempty ∧ ∃ U ∈ 𝒰, V ⊆ U}
  obtain ⟨M, ⟨hMG, hMdisj⟩, hMmax⟩ :=
    zorn_subset {M : Set (Set X) | M ⊆ Good ∧ M.PairwiseDisjoint id} fun c hc hchain ↦ by
      refine ⟨⋃₀ c, ⟨sUnion_subset fun M hMc ↦ (hc hMc).1, ?_⟩,
        fun M hMc ↦ subset_sUnion_of_mem hMc⟩
      intro U₁ hU₁ U₂ hU₂ hne
      rcases mem_sUnion.1 hU₁ with ⟨M₁, hM₁c, hU₁M₁⟩
      rcases mem_sUnion.1 hU₂ with ⟨M₂, hM₂c, hU₂M₂⟩
      rcases hchain.total hM₁c hM₂c with h12 | h21
      · exact (hc hM₂c).2 (h12 hU₁M₁) hU₂M₂ hne
      · exact (hc hM₁c).2 hU₁M₁ (h21 hU₂M₂) hne
  have hMc : M.Countable := hccc M (fun V hVM ↦ ⟨(hMG hVM).1, (hMG hVM).2.1⟩) hMdisj
  have hpick : ∀ V : M, ∃ U ∈ 𝒰, V.val ⊆ U := fun V ↦ (hMG V.property).2.2
  choose Uof hUof𝒰 hVsubU using hpick
  let 𝒞 : Set (Set X) := range Uof
  have h𝒞c : 𝒞.Countable := by
    have : Countable M := hMc.to_subtype
    exact countable_range Uof
  refine ⟨𝒞, by rintro _ ⟨V, rfl⟩; exact hUof𝒰 V, h𝒞c, fun x hx ↦ ?_⟩
  rcases mem_sUnion.1 hx with ⟨U, hU𝒰, hxU⟩
  rw [mem_closure_iff]
  intro O hOo hxO
  by_contra hno
  let V : Set X := O ∩ U
  have hVgood : V ∈ Good := ⟨hOo.inter (h𝒰o U hU𝒰), ⟨x, hxO, hxU⟩, U, hU𝒰, inter_subset_right⟩
  have hdisj : ∀ W ∈ M, Disjoint V W := fun W hWM ↦ by
    rw [disjoint_left]
    intro y hyV hyW
    have hy𝒞 : y ∈ ⋃₀ 𝒞 := mem_sUnion.2 ⟨Uof ⟨W, hWM⟩, ⟨⟨W, hWM⟩, rfl⟩, hVsubU ⟨W, hWM⟩ hyW⟩
    exact hno ⟨y, hyV.1, hy𝒞⟩
  have hM' : insert V M ⊆ Good ∧ (insert V M).PairwiseDisjoint id := by
    refine ⟨insert_subset hVgood hMG, ?_⟩
    rw [pairwiseDisjoint_insert]
    exact ⟨hMdisj, fun W hWM _ ↦ hdisj W hWM⟩
  have hVM : V ∈ M := (hMmax hM' (subset_insert V M)) (mem_insert V M)
  have hx𝒞 : x ∈ ⋃₀ 𝒞 := mem_sUnion.2 ⟨Uof ⟨V, hVM⟩, ⟨⟨V, hVM⟩, rfl⟩, hVsubU ⟨V, hVM⟩ ⟨hxO, hxU⟩⟩
  exact hno ⟨x, hxO, hx𝒞⟩

/-- Every compact Hausdorff space admitting an independent family of pairs of disjoint closed
sets indexed by `Set ℕ` contains a topological copy of `βℕ`. -/
private theorem containsBetaNat_of_independent_closed_pairs [CompactSpace X] [T2Space X]
    {A B : Set ℕ → Set X}
    (hAc : ∀ S, IsClosed (A S)) (hBc : ∀ S, IsClosed (B S))
    (hdisj : ∀ S, Disjoint (A S) (B S))
    (hind : ∀ (F G : Finset (Set ℕ)), Disjoint F G →
      ((⋂ S ∈ F, A S) ∩ (⋂ S ∈ G, B S)).Nonempty) :
    ContainsBetaNat X := by
  classical
  have hx_ex : ∀ n : ℕ, ∃ x : X, ∀ S : Set ℕ, x ∈ (if n ∈ S then A S else B S) := by
    intro n
    let C : Set ℕ → Set X := fun S ↦ if n ∈ S then A S else B S
    have hCc : ∀ S, IsClosed (C S) := fun S ↦ by
      dsimp only [C]; split_ifs
      · exact hAc S
      · exact hBc S
    let Kfin : Finset (Set ℕ) → Set X := fun t ↦ ⋂ S ∈ t, C S
    have hKfin_cl : ∀ t, IsClosed (Kfin t) := fun t ↦ isClosed_biInter fun S _ ↦ hCc S
    have hKfin_ne : ∀ t : Finset (Set ℕ), (Kfin t).Nonempty := by
      intro t
      let F : Finset (Set ℕ) := t.filter (fun S ↦ n ∈ S)
      let G : Finset (Set ℕ) := t.filter (fun S ↦ n ∉ S)
      have hFG : Disjoint F G := Finset.disjoint_left.2 fun S hSF hSG ↦
        (Finset.mem_filter.1 hSG).2 (Finset.mem_filter.1 hSF).2
      obtain ⟨z, hzF, hzG⟩ := hind F G hFG
      refine ⟨z, mem_iInter₂.2 fun S hSt ↦ ?_⟩
      dsimp only [C]
      split_ifs with hnS
      · exact mem_iInter₂.1 hzF S (Finset.mem_filter.2 ⟨hSt, hnS⟩)
      · exact mem_iInter₂.1 hzG S (Finset.mem_filter.2 ⟨hSt, hnS⟩)
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Kfin
      (fun t₁ t₂ ↦ ⟨t₁ ∪ t₂,
        fun z hz ↦ mem_iInter₂.2 fun S hS ↦ mem_iInter₂.1 hz S (Finset.mem_union_left _ hS),
        fun z hz ↦ mem_iInter₂.2 fun S hS ↦ mem_iInter₂.1 hz S (Finset.mem_union_right _ hS)⟩)
      hKfin_ne (fun t ↦ (hKfin_cl t).isCompact) hKfin_cl
    refine ⟨x, fun S ↦ ?_⟩
    exact mem_iInter₂.1 (mem_iInter.1 hx {S}) S (Finset.mem_singleton_self S)
  choose x hx using hx_ex
  let g : Ultrafilter ℕ → X := Ultrafilter.extend x
  have hg_cont : Continuous g := continuous_ultrafilter_extend x
  have hmem_closure_pure : ∀ (w : Ultrafilter ℕ) (T : Set ℕ),
      T ∈ w → w ∈ closure ((pure : ℕ → Ultrafilter ℕ) '' T) := by
    intro w T hTw
    rw [mem_closure_iff]
    intro O hOo hwO
    obtain ⟨U, ⟨s, rfl⟩, hws, hsO⟩ := ultrafilterBasis_is_basis.isOpen_iff.1 hOo w hwO
    have hst : (s ∩ T).Nonempty := w.nonempty_of_mem (Filter.inter_mem hws hTw)
    obtain ⟨n, hns, hnT⟩ := hst
    exact ⟨pure n, hsO (by simpa [ultrafilterBasis] using hns), ⟨n, hnT, rfl⟩⟩
  have hg_inj : Injective g := by
    intro u v huv
    by_contra hne
    have hex : ∃ S : Set ℕ, S ∈ u ∧ S ∉ v := by
      by_contra hall
      push Not at hall
      exact hne (Ultrafilter.ext fun S ↦ ⟨fun h ↦ hall S h, fun h ↦ by
        by_contra hnot
        have hc : Sᶜ ∈ u := Ultrafilter.compl_mem_iff_notMem.2 hnot
        exact Ultrafilter.compl_notMem_iff.2 h (hall Sᶜ hc)⟩)
    obtain ⟨S, hSu, hSv⟩ := hex
    have hSvc : Sᶜ ∈ v := Ultrafilter.compl_mem_iff_notMem.2 hSv
    have hgu : g u ∈ A S := by
      have h1 : g u ∈ closure (g '' ((pure : ℕ → Ultrafilter ℕ) '' S)) :=
        image_closure_subset_closure_image hg_cont ⟨u, hmem_closure_pure u S hSu, rfl⟩
      refine closure_minimal ?_ (hAc S) h1
      rintro _ ⟨_, ⟨n, hnS, rfl⟩, rfl⟩
      have hext : g (pure n) = x n := congrFun (ultrafilter_extend_extends x) n
      rw [hext]
      simpa only [hnS, ↓reduceIte] using hx n S
    have hgv : g v ∈ B S := by
      have h1 : g v ∈ closure (g '' ((pure : ℕ → Ultrafilter ℕ) '' Sᶜ)) :=
        image_closure_subset_closure_image hg_cont ⟨v, hmem_closure_pure v Sᶜ hSvc, rfl⟩
      refine closure_minimal ?_ (hBc S) h1
      rintro _ ⟨_, ⟨n, hnSc, rfl⟩, rfl⟩
      have hext : g (pure n) = x n := congrFun (ultrafilter_extend_extends x) n
      rw [hext]
      have hnot : n ∉ S := hnSc
      simpa only [hnot, ↓reduceIte] using hx n S
    exact (disjoint_left.1 (hdisj S)) hgu (huv ▸ hgv)
  exact ⟨⟨g, (hg_cont.isClosedEmbedding hg_inj).isEmbedding⟩⟩

/-- Single-stage Šapirovskii finite cover: if no point of a nonempty compact Hausdorff space `X`
has `𝒱` as a local `π`-base, then `X` admits a finite open cover `U i` with disjoint-closure open
partners `W i` that each meet every member of `𝒱`. -/
private theorem shapirovskii_finite_cover_step [CompactSpace X] [T2Space X]
    {𝒱 : Set (Set X)}
    (hno : ∀ x : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ∀ V ∈ 𝒱, ¬ V ⊆ O) :
    ∃ (n : ℕ) (U W : Fin n → Set X),
      (∀ i, IsOpen (U i)) ∧ (∀ i, IsOpen (W i)) ∧
      (∀ i, Disjoint (closure (U i)) (closure (W i))) ∧
      (⋃ i : Fin n, U i = Set.univ) ∧
      (∀ V ∈ 𝒱, ∀ i : Fin n, (V ∩ W i).Nonempty) := by
  classical
  have hpoint : ∀ x : X, ∃ U W : Set X, IsOpen U ∧ IsOpen W ∧ x ∈ U ∧
      Disjoint (closure U) (closure W) ∧ ∀ V ∈ 𝒱, (V ∩ W).Nonempty := by
    intro x
    obtain ⟨O, hOo, hxO, hOmiss⟩ := hno x
    obtain ⟨K₁, hK₁nhds, hK₁c, hK₁O⟩ := exists_mem_nhds_isClosed_subset (hOo.mem_nhds hxO)
    obtain ⟨G, hGK₁, hGo, hxG⟩ := mem_nhds_iff.1 hK₁nhds
    have hclG : closure G ⊆ O := (closure_minimal hGK₁ hK₁c).trans hK₁O
    obtain ⟨K₂, hK₂nhds, hK₂c, hK₂G⟩ := exists_mem_nhds_isClosed_subset (hGo.mem_nhds hxG)
    obtain ⟨U, hUK₂, hUo, hxU⟩ := mem_nhds_iff.1 hK₂nhds
    have hclU : closure U ⊆ G := (closure_minimal hUK₂ hK₂c).trans hK₂G
    let W : Set X := (closure G)ᶜ
    have hWo : IsOpen W := isClosed_closure.isOpen_compl
    have hclW : closure W ⊆ Gᶜ :=
      closure_minimal (fun y hy hyG ↦ hy (subset_closure hyG)) hGo.isClosed_compl
    refine ⟨U, W, hUo, hWo, hxU, disjoint_left.2 fun y hyU hyW ↦ hclW hyW (hclU hyU),
      fun V hV𝒱 ↦ ?_⟩
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hVsub : V ⊆ O := fun y hyV ↦ by
      apply hclG
      by_contra hnot
      have : y ∈ V ∩ W := ⟨hyV, hnot⟩
      rw [hemp] at this
      exact this
    exact hOmiss V hV𝒱 hVsub
  choose Ux Wx hUxo hWxo hxUx hUWdisj hWxmeet using hpoint
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover Ux hUxo (fun x _ ↦ mem_iUnion.2 ⟨x, hxUx x⟩)
  let e : Fin t.card ≃ t := (t.equivFin).symm
  refine ⟨t.card, fun i ↦ Ux (e i).val, fun i ↦ Wx (e i).val,
    fun i ↦ hUxo _, fun i ↦ hWxo _, fun i ↦ hUWdisj _, ?_, fun V hV i ↦ hWxmeet _ V hV⟩
  ext y
  simp only [mem_iUnion, mem_univ, iff_true]
  rcases mem_iUnion₂.1 (ht (mem_univ y)) with ⟨x, hxt, hyx⟩
  refine ⟨e.symm ⟨x, hxt⟩, ?_⟩
  simpa only [Equiv.apply_symm_apply] using hyx

private theorem mk_finset_le_continuum {α : Type u} (hα : #α ≤ 𝔠) : #(Finset α) ≤ 𝔠 := by
  classical
  calc
    #(Finset α) ≤ #(List α) := Cardinal.mk_le_of_surjective List.toFinset_surjective
    _ ≤ max (ℵ₀ : Cardinal.{u}) #α := Cardinal.mk_list_le_max α
    _ ≤ 𝔠 := max_le Cardinal.aleph0_lt_continuum.le hα

private theorem mk_iUnion_le_continuum_of_lift {ι : Type} {α : Type u}
    (hι : Cardinal.lift.{u, 0} #ι ≤ (𝔠 : Cardinal.{u})) (f : ι → Set α)
    (hf : ∀ i, #(f i) ≤ 𝔠) : #(⋃ i, f i) ≤ 𝔠 := by
  let g : (Σ i : ULift.{u, 0} ι, f i.down) → ⋃ i, f i :=
    fun p ↦ ⟨p.2.val, mem_iUnion.2 ⟨p.1.down, p.2.property⟩⟩
  have hsurj : Surjective g := by
    rintro ⟨x, hx⟩
    rcases mem_iUnion.1 hx with ⟨i, hi⟩
    exact ⟨⟨ULift.up i, ⟨x, hi⟩⟩, rfl⟩
  calc
    #(⋃ i, f i) ≤ #(Σ i : ULift.{u, 0} ι, f i.down) := Cardinal.mk_le_of_surjective hsurj
    _ = Cardinal.sum (fun i : ULift.{u, 0} ι ↦ #(f i.down)) := Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : ULift.{u, 0} ι ↦ (𝔠 : Cardinal.{u})) :=
      Cardinal.sum_le_sum _ _ fun i ↦ hf i.down
    _ = Cardinal.lift.{u, 0} #ι * 𝔠 := by
      rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift]
    _ ≤ 𝔠 * 𝔠 := mul_le_mul' hι le_rfl
    _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le

private theorem mk_arrow_nat_option_le_continuum {α : Type u} (hα : #α ≤ 𝔠) :
    #(ULift.{u} ℕ → Option α) ≤ 𝔠 := by
  have hnat : #(ULift.{u} ℕ) = (ℵ₀ : Cardinal.{u}) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
  have hOpt : #(Option α) ≤ 𝔠 := by
    rw [Cardinal.mk_option]
    calc
      #α + 1 ≤ 𝔠 + 𝔠 :=
        add_le_add hα (one_le_aleph0.trans Cardinal.aleph0_lt_continuum.le)
      _ = 𝔠 := Cardinal.add_eq_self Cardinal.aleph0_lt_continuum.le
  calc
    #(ULift.{u} ℕ → Option α) = #(Option α) ^ #(ULift.{u} ℕ) := by
      rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
    _ = #(Option α) ^ (ℵ₀ : Cardinal.{u}) := by rw [hnat]
    _ ≤ 𝔠 ^ (ℵ₀ : Cardinal.{u}) := Cardinal.power_le_power_right hOpt
    _ = (2 ^ (ℵ₀ : Cardinal.{u})) ^ (ℵ₀ : Cardinal.{u}) := by rw [Cardinal.two_power_aleph0]
    _ = 2 ^ ((ℵ₀ : Cardinal.{u}) * ℵ₀) := by rw [← Cardinal.power_mul]
    _ = 2 ^ (ℵ₀ : Cardinal.{u}) := by rw [Cardinal.mul_eq_self le_rfl]
    _ = 𝔠 := Cardinal.two_power_aleph0

/-- Auxiliary recursion for Šapirovskii's splitting theorem: builds a `Stage 𝔠`-indexed sequence of
finite open covers `(UOf α, WOf α)` whose `WOf α i` meet every finite intersection of earlier
sets. -/
private theorem shapirovskii_stage_sequence [CompactSpace X] [T2Space X]
    (hno_all : ∀ (x : X) (ℬ : Set (Set X)), #ℬ ≤ 𝔠 → (∀ P ∈ ℬ, IsOpen P ∧ P.Nonempty) →
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ P ∈ ℬ, ¬ P ⊆ U) :
    ∃ (nOf : Stage (𝔠 : Cardinal.{u}) → ℕ)
      (UOf : (α : Stage (𝔠 : Cardinal.{u})) → Fin (nOf α) → Set X)
      (WOf : (α : Stage (𝔠 : Cardinal.{u})) → Fin (nOf α) → Set X),
      ∀ α : Stage (𝔠 : Cardinal.{u}),
        (∀ i : Fin (nOf α), IsOpen (UOf α i)) ∧
        (∀ i : Fin (nOf α), IsOpen (WOf α i)) ∧
        (∀ i : Fin (nOf α), Disjoint (closure (UOf α i)) (closure (WOf α i))) ∧
        (⋃ i : Fin (nOf α), UOf α i = Set.univ) ∧
        ∀ (F : Finset (Σ β : Iio α, ULift.{u} (Fin (nOf β.val) × Bool))),
          let V := ⋂ a ∈ F, if a.2.down.2 then UOf a.1.val a.2.down.1 else WOf a.1.val a.2.down.1
          V.Nonempty → ∀ i : Fin (nOf α), (V ∩ WOf α i).Nonempty := by
  classical
  let Idx := Stage (𝔠 : Cardinal.{u})
  have hκ_inf : (ℵ₀ : Cardinal.{u}) ≤ 𝔠 := Cardinal.aleph0_lt_continuum.le
  let RecData := Σ n : ℕ, (Fin n → Set X) × (Fin n → Set X)
  let AtomOf : (α : Idx) → (∀ β < α, RecData) → Type u := fun α prev ↦
    Σ β : Iio α, ULift.{u} (Fin (prev β.val β.property).1 × Bool)
  let evalAtomOf {α : Idx} (prev : ∀ β < α, RecData) (a : AtomOf α prev) : Set X :=
    if a.2.down.2 then (prev a.1.val a.1.property).2.1 a.2.down.1
    else (prev a.1.val a.1.property).2.2 a.2.down.1
  let stepRec : (α : Idx) → (∀ β < α, RecData) → RecData := fun α prev ↦
    let 𝒱 : Set (Set X) :=
      {V : Set X | V.Nonempty ∧ ∃ F : Finset (AtomOf α prev), V = ⋂ a ∈ F, evalAtomOf prev a}
    if h : #𝒱 ≤ 𝔠 ∧ ∀ V ∈ 𝒱, IsOpen V ∧ V.Nonempty then
      let hex := shapirovskii_finite_cover_step (X := X) (𝒱 := 𝒱) (fun x ↦ hno_all x 𝒱 h.1 h.2)
      let n := Classical.choose hex
      let h1 := Classical.choose_spec hex
      let U := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let W := Classical.choose h2
      ⟨n, U, W⟩
    else ⟨0, Fin.elim0, Fin.elim0⟩
  let recArr : Idx → RecData := wellFounded_lt.fix stepRec
  let nOf : Idx → ℕ := fun α ↦ (recArr α).1
  let UOf : (α : Idx) → Fin (nOf α) → Set X := fun α ↦ (recArr α).2.1
  let WOf : (α : Idx) → Fin (nOf α) → Set X := fun α ↦ (recArr α).2.2
  let Atom (α : Idx) : Type u := Σ β : Iio α, ULift.{u} (Fin (nOf β.val) × Bool)
  let evalAtom {α : Idx} (a : Atom α) : Set X :=
    if a.2.down.2 then UOf a.1.val a.2.down.1 else WOf a.1.val a.2.down.1
  let 𝒱 (α : Idx) : Set (Set X) :=
    {V : Set X | V.Nonempty ∧ ∃ F : Finset (Atom α), V = ⋂ a ∈ F, evalAtom a}
  refine ⟨nOf, UOf, WOf, fun α ↦ ?_⟩
  have hrec_props : ∀ α : Idx,
      (∀ i : Fin (nOf α), IsOpen (UOf α i)) ∧
      (∀ i : Fin (nOf α), IsOpen (WOf α i)) ∧
      (∀ i : Fin (nOf α), Disjoint (closure (UOf α i)) (closure (WOf α i))) ∧
      (⋃ i : Fin (nOf α), UOf α i = Set.univ) ∧
      (∀ V ∈ 𝒱 α, ∀ i : Fin (nOf α), (V ∩ WOf α i).Nonempty) := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      have hAtomCard : #(Atom α) ≤ 𝔠 := by
        have hIio : #(Iio α) ≤ 𝔠 := cardinal_Iio_le α
        calc
          #(Atom α) = Cardinal.sum (fun β : Iio α ↦
              #(ULift.{u} (Fin (nOf β.val) × Bool))) := Cardinal.mk_sigma _
          _ ≤ Cardinal.sum (fun _ : Iio α ↦ (ℵ₀ : Cardinal.{u})) := by
            refine Cardinal.sum_le_sum _ _ fun β ↦ ?_
            rw [Cardinal.mk_uLift]
            have hfin : #(Fin (nOf β.val) × Bool) ≤ (ℵ₀ : Cardinal.{0}) := Cardinal.mk_le_aleph0
            simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{u, 0}.2 hfin
          _ = #(Iio α) * ℵ₀ := by simp
          _ ≤ 𝔠 * 𝔠 := mul_le_mul' hIio hκ_inf
          _ = 𝔠 := Cardinal.mul_eq_self hκ_inf
      have h𝒱card : #(𝒱 α) ≤ 𝔠 := by
        let fF : Finset (Atom α) → Set X := fun F ↦ ⋂ a ∈ F, evalAtom a
        have hsub : 𝒱 α ⊆ range fF := fun V ⟨_, F, hF⟩ ↦ ⟨F, hF.symm⟩
        exact (Cardinal.mk_le_mk_of_subset hsub).trans
          (Cardinal.mk_range_le.trans (mk_finset_le_continuum hAtomCard))
      have h𝒱open : ∀ V ∈ 𝒱 α, IsOpen V ∧ V.Nonempty := by
        rintro V ⟨hVne, F, rfl⟩
        refine ⟨isOpen_biInter_finset fun a _ ↦ ?_, hVne⟩
        dsimp only [evalAtom]
        split_ifs
        · exact (ih a.1.val a.1.property).1 a.2.down.1
        · exact (ih a.1.val a.1.property).2.1 a.2.down.1
      have hrec_eq : recArr α = stepRec α (fun β _ ↦ recArr β) := by
        dsimp only [recArr]; rw [WellFounded.fix_eq]
      have hcond : #(𝒱 α) ≤ 𝔠 ∧ ∀ V ∈ 𝒱 α, IsOpen V ∧ V.Nonempty := ⟨h𝒱card, h𝒱open⟩
      have hex := shapirovskii_finite_cover_step (X := X) (𝒱 := 𝒱 α)
        (fun x ↦ hno_all x (𝒱 α) hcond.1 hcond.2)
      have hstep_eq : stepRec α (fun β _ ↦ recArr β) =
          ⟨Classical.choose hex, Classical.choose (Classical.choose_spec hex),
            Classical.choose (Classical.choose_spec (Classical.choose_spec hex))⟩ := by
        dsimp only [stepRec]
        exact dite_eq_left_of_eq_true (eq_true hcond)
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
      have hAll : recArr α =
          ⟨Classical.choose hex, Classical.choose (Classical.choose_spec hex),
            Classical.choose (Classical.choose_spec (Classical.choose_spec hex))⟩ :=
        hrec_eq.trans hstep_eq
      dsimp only [nOf, UOf, WOf]
      rw [hAll]
      exact hspec
  have hα := hrec_props α
  exact ⟨hα.1, hα.2.1, hα.2.2.1, hα.2.2.2.1, fun F hVne i ↦ hα.2.2.2.2 _ ⟨hVne, F, rfl⟩ i⟩

omit [TopologicalSpace X] in
/-- Given a cofinal subset `J ⊆ Stage 𝔠` and an unblocked pair `(U', W')` over `V₀`, transfinitely
select a strictly increasing independent subfamily indexed by `Stage 𝔠`. -/
private theorem shapirovskii_build_independent_sel
    {J : Set (Stage (𝔠 : Cardinal.{u}))}
    (hJcof : ∀ α : Stage (𝔠 : Cardinal.{u}), ∃ β ∈ J, α < β)
    {V₀ : Set X} (hV₀ne : V₀.Nonempty)
    {U' W' : Stage (𝔠 : Cardinal.{u}) → Set X}
    (hnext : ∀ (F G : Finset (Stage (𝔠 : Cardinal.{u}))),
      Disjoint F G → (∀ β ∈ F, β ∈ J) → (∀ β ∈ G, β ∈ J) →
      (V₀ ∩ (⋂ β ∈ F, U' β) ∩ (⋂ β ∈ G, W' β)).Nonempty →
      ∃ γ : Stage (𝔠 : Cardinal.{u}), ∀ β ∈ J, γ < β →
        ((V₀ ∩ (⋂ β ∈ F, U' β) ∩ (⋂ β ∈ G, W' β)) ∩ U' β).Nonempty ∧
        ((V₀ ∩ (⋂ β ∈ F, U' β) ∩ (⋂ β ∈ G, W' β)) ∩ W' β).Nonempty) :
    ∃ sel : Stage (𝔠 : Cardinal.{u}) → {β : Stage (𝔠 : Cardinal.{u}) // β ∈ J},
      ∀ ξ : Stage (𝔠 : Cardinal.{u}),
        (∀ η < ξ, (sel η).val < (sel ξ).val) ∧
        ∀ (F G : Finset (Iio ξ)), Disjoint F G →
          ((V₀ ∩ (⋂ β ∈ F.image fun η ↦ (sel η.val).val, U' β) ∩
              (⋂ β ∈ G.image fun η ↦ (sel η.val).val, W' β)) ∩ U' (sel ξ).val).Nonempty ∧
          ((V₀ ∩ (⋂ β ∈ F.image fun η ↦ (sel η.val).val, U' β) ∩
              (⋂ β ∈ G.image fun η ↦ (sel η.val).val, W' β)) ∩ W' (sel ξ).val).Nonempty := by
  classical
  let Idx := Stage (𝔠 : Cardinal.{u})
  have hκ_inf : (ℵ₀ : Cardinal.{u}) ≤ 𝔠 := Cardinal.aleph0_lt_continuum.le
  obtain ⟨α₀⟩ := nonempty_stage hκ_inf
  let Piece (F G : Finset Idx) : Set X := V₀ ∩ (⋂ β ∈ F, U' β) ∩ (⋂ β ∈ G, W' β)
  let PickData := {β : Idx // β ∈ J}
  let stepPick : (ξ : Idx) → (∀ η < ξ, PickData) → PickData := fun ξ prev ↦
    let Pair := {p : Finset (Iio ξ) × Finset (Iio ξ) // Disjoint p.1 p.2}
    let boundOf : Pair → Idx := fun p ↦
      let F := p.val.1.image fun η ↦ (prev η.val η.property).val
      let G := p.val.2.image fun η ↦ (prev η.val η.property).val
      if h : Disjoint F G ∧ (∀ β ∈ F, β ∈ J) ∧ (∀ β ∈ G, β ∈ J) ∧ (Piece F G).Nonempty then
        Classical.choose (hnext F G h.1 h.2.1 h.2.2.1 h.2.2.2)
      else α₀
    let sumIdx : Sum (Iio ξ) Pair → Idx := fun s ↦
      match s with
      | Sum.inl η => (prev η.val η.property).val
      | Sum.inr p => boundOf p
    if hbd : ∃ b : Idx, ∀ s, sumIdx s < b then
      let b := Classical.choose hbd
      let hJ := hJcof b
      ⟨Classical.choose hJ, (Classical.choose_spec hJ).1⟩
    else
      let hJ := hJcof α₀
      ⟨Classical.choose hJ, (Classical.choose_spec hJ).1⟩
  let sel : Idx → PickData := wellFounded_lt.fix stepPick
  refine ⟨sel, fun ξ ↦ ?_⟩
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    have hsel_mono_prev : ∀ {η₁ η₂ : Iio ξ}, η₁ < η₂ → (sel η₁.val).val < (sel η₂.val).val :=
      fun {η₁ η₂} hlt ↦ (ih η₂.val η₂.property).1 η₁.val hlt
    have hsel_inj_prev : Injective (fun η : Iio ξ ↦ (sel η.val).val) := by
      intro η₁ η₂ hEq
      dsimp only at hEq
      rcases lt_trichotomy η₁ η₂ with hlt | rfl | hgt
      · exact False.elim ((lt_irrefl _) (hEq ▸ hsel_mono_prev hlt))
      · rfl
      · exact False.elim ((lt_irrefl _) (hEq ▸ hsel_mono_prev hgt))
    have hprev_ne : ∀ (F G : Finset (Iio ξ)), Disjoint F G →
        (Piece (F.image fun η ↦ (sel η.val).val) (G.image fun η ↦ (sel η.val).val)).Nonempty := by
      intro F G
      generalize hm : (F ∪ G).card = m
      induction m generalizing F G with
      | zero =>
        intro _
        have hFe : F = ∅ := Finset.subset_empty.1
          (Finset.subset_union_left.trans (Finset.card_eq_zero.1 hm).subset)
        have hGe : G = ∅ := Finset.subset_empty.1
          (Finset.subset_union_right.trans (Finset.card_eq_zero.1 hm).subset)
        subst hFe; subst hGe
        simpa only [Piece, Finset.image_empty, Finset.notMem_empty, iInter_of_empty,
          iInter_univ, inter_univ] using hV₀ne
      | succ m _ =>
        intro hFG
        have hne : (F ∪ G).Nonempty := Finset.card_pos.1 (by omega)
        let top : Iio ξ := (F ∪ G).max' hne
        have htop_mem : top ∈ F ∪ G := Finset.max'_mem (F ∪ G) hne
        let F' : Finset (Iio top.val) :=
          (F.erase top).attach.image fun η ↦
            ⟨η.val.val, lt_of_le_of_ne
              (Finset.le_max' (F ∪ G) η.val
                (Finset.mem_union_left _ (Finset.mem_of_mem_erase η.property)))
              (Finset.mem_erase.1 η.property).1⟩
        let G' : Finset (Iio top.val) :=
          (G.erase top).attach.image fun η ↦
            ⟨η.val.val, lt_of_le_of_ne
              (Finset.le_max' (F ∪ G) η.val
                (Finset.mem_union_right _ (Finset.mem_of_mem_erase η.property)))
              (Finset.mem_erase.1 η.property).1⟩
        have hF'G' : Disjoint F' G' := Finset.disjoint_left.2 fun a haF haG ↦ by
          rcases Finset.mem_image.1 haF with ⟨⟨η₁, hη₁⟩, _, h1⟩
          rcases Finset.mem_image.1 haG with ⟨⟨η₂, hη₂⟩, _, h2⟩
          have hEq : η₁ = η₂ :=
            Subtype.ext (congrArg (Subtype.val : Iio top.val → Idx) (h1.trans h2.symm))
          exact Finset.disjoint_left.1 hFG (Finset.mem_of_mem_erase hη₁)
            (hEq ▸ Finset.mem_of_mem_erase hη₂)
        have hF'img : F'.image (fun η ↦ (sel η.val).val) =
            (F.erase top).image (fun η ↦ (sel η.val).val) := by
          ext β; simp only [Finset.mem_image]
          constructor
          · rintro ⟨a, haF', rfl⟩
            rcases Finset.mem_image.1 haF' with ⟨⟨η, hη⟩, _, rfl⟩
            exact ⟨η, hη, rfl⟩
          · rintro ⟨η, hη, rfl⟩
            have hlt : η < top := lt_of_le_of_ne
              (Finset.le_max' (F ∪ G) η
                (Finset.mem_union_left _ (Finset.mem_of_mem_erase hη)))
              (Finset.mem_erase.1 hη).1
            exact ⟨⟨η.val, hlt⟩, Finset.mem_image.2 ⟨⟨η, hη⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
        have hG'img : G'.image (fun η ↦ (sel η.val).val) =
            (G.erase top).image (fun η ↦ (sel η.val).val) := by
          ext β; simp only [Finset.mem_image]
          constructor
          · rintro ⟨a, haG', rfl⟩
            rcases Finset.mem_image.1 haG' with ⟨⟨η, hη⟩, _, rfl⟩
            exact ⟨η, hη, rfl⟩
          · rintro ⟨η, hη, rfl⟩
            have hlt : η < top := lt_of_le_of_ne
              (Finset.le_max' (F ∪ G) η
                (Finset.mem_union_right _ (Finset.mem_of_mem_erase hη)))
              (Finset.mem_erase.1 hη).1
            exact ⟨⟨η.val, hlt⟩, Finset.mem_image.2 ⟨⟨η, hη⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
        have htop_step := (ih top.val top.property).2 F' G' hF'G'
        rw [hF'img, hG'img] at htop_step
        rcases Finset.mem_union.1 htop_mem with htopF | htopG
        · rw [Finset.erase_eq_of_notMem (Finset.disjoint_left.1 hFG htopF)] at htop_step
          obtain ⟨x, hx⟩ := htop_step.1
          refine ⟨x, ⟨hx.1.1.1, mem_iInter₂.2 fun β hβ ↦ ?_⟩, hx.1.2⟩
          rcases Finset.mem_image.1 hβ with ⟨η, hηF, rfl⟩
          by_cases hη : η = top
          · exact hη ▸ hx.2
          · exact mem_iInter₂.1 hx.1.1.2 _
              (Finset.mem_image.2 ⟨η, Finset.mem_erase.2 ⟨hη, hηF⟩, rfl⟩)
        · rw [Finset.erase_eq_of_notMem (Finset.disjoint_right.1 hFG htopG)] at htop_step
          obtain ⟨x, hx⟩ := htop_step.2
          refine ⟨x, hx.1.1, mem_iInter₂.2 fun β hβ ↦ ?_⟩
          rcases Finset.mem_image.1 hβ with ⟨η, hηG, rfl⟩
          by_cases hη : η = top
          · exact hη ▸ hx.2
          · exact mem_iInter₂.1 hx.1.2 _
              (Finset.mem_image.2 ⟨η, Finset.mem_erase.2 ⟨hη, hηG⟩, rfl⟩)
    let Pair := {p : Finset (Iio ξ) × Finset (Iio ξ) // Disjoint p.1 p.2}
    let boundOf : Pair → Idx := fun p ↦
      let F := p.val.1.image fun η ↦ (sel η.val).val
      let G := p.val.2.image fun η ↦ (sel η.val).val
      if h : Disjoint F G ∧ (∀ β ∈ F, β ∈ J) ∧ (∀ β ∈ G, β ∈ J) ∧ (Piece F G).Nonempty then
        Classical.choose (hnext F G h.1 h.2.1 h.2.2.1 h.2.2.2)
      else α₀
    let sumIdx : Sum (Iio ξ) Pair → Idx := fun s ↦
      match s with
      | Sum.inl η => (sel η.val).val
      | Sum.inr p => boundOf p
    have hIio_c : #(Iio ξ) ≤ 𝔠 := cardinal_Iio_le ξ
    have hPair_c : #Pair ≤ 𝔠 := by
      calc
        #Pair ≤ #(Finset (Iio ξ) × Finset (Iio ξ)) := Cardinal.mk_subtype_le _
        _ = #(Finset (Iio ξ)) * #(Finset (Iio ξ)) := by simp [Cardinal.mk_prod]
        _ ≤ 𝔠 * 𝔠 :=
          mul_le_mul' (mk_finset_le_continuum hIio_c) (mk_finset_le_continuum hIio_c)
        _ = 𝔠 := Cardinal.mul_eq_self hκ_inf
    have hSum_c : #(Sum (Iio ξ) Pair) ≤ 𝔠 := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact (add_le_add hIio_c hPair_c).trans (Cardinal.add_eq_self hκ_inf).le
    have hbd : ∃ b : Idx, ∀ s, sumIdx s < b := exists_strict_upper_bound hκ_inf hSum_c sumIdx
    have hsel_eq : sel ξ =
        ⟨Classical.choose (hJcof (Classical.choose hbd)),
          (Classical.choose_spec (hJcof (Classical.choose hbd))).1⟩ := by
      have hfix : sel ξ = stepPick ξ (fun η _ ↦ sel η) := by
        dsimp only [sel]; rw [WellFounded.fix_eq]
      rw [hfix]; dsimp only [stepPick]; exact dite_eq_left_of_eq_true (eq_true hbd)
    have hsel_gt : Classical.choose hbd < (sel ξ).val := by
      rw [hsel_eq]; exact (Classical.choose_spec (hJcof (Classical.choose hbd))).2
    have hbd_spec : ∀ s, sumIdx s < Classical.choose hbd := Classical.choose_spec hbd
    refine ⟨fun η hη ↦ (hbd_spec (Sum.inl ⟨η, hη⟩)).trans hsel_gt, fun F G hFG ↦ ?_⟩
    let p : Pair := ⟨(F, G), hFG⟩
    let Fimg := F.image fun η ↦ (sel η.val).val
    let Gimg := G.image fun η ↦ (sel η.val).val
    have hFGimg : Disjoint Fimg Gimg := Finset.disjoint_left.2 fun β hβF hβG ↦ by
      rcases Finset.mem_image.1 hβF with ⟨η₁, hη₁, rfl⟩
      rcases Finset.mem_image.1 hβG with ⟨η₂, hη₂, hEq⟩
      exact Finset.disjoint_left.1 hFG hη₁ ((hsel_inj_prev hEq.symm) ▸ hη₂)
    have hFJimg : ∀ β ∈ Fimg, β ∈ J := fun β hβ ↦ by
      rcases Finset.mem_image.1 hβ with ⟨η, _, rfl⟩; exact (sel η.val).property
    have hGJimg : ∀ β ∈ Gimg, β ∈ J := fun β hβ ↦ by
      rcases Finset.mem_image.1 hβ with ⟨η, _, rfl⟩; exact (sel η.val).property
    have hPimg : (Piece Fimg Gimg).Nonempty := hprev_ne F G hFG
    have hok : Disjoint Fimg Gimg ∧ (∀ β ∈ Fimg, β ∈ J) ∧ (∀ β ∈ Gimg, β ∈ J) ∧
        (Piece Fimg Gimg).Nonempty := ⟨hFGimg, hFJimg, hGJimg, hPimg⟩
    have hbound_eq : boundOf p =
        Classical.choose (hnext Fimg Gimg hFGimg hFJimg hGJimg hPimg) := by
      dsimp only [boundOf]; exact dite_eq_left_of_eq_true (eq_true hok)
    have hlt : Classical.choose (hnext Fimg Gimg hFGimg hFJimg hGJimg hPimg) < (sel ξ).val := by
      rw [← hbound_eq]; exact (hbd_spec (Sum.inr p)).trans hsel_gt
    exact (Classical.choose_spec (hnext Fimg Gimg hFGimg hFJimg hGJimg hPimg))
      (sel ξ).val (sel ξ).property hlt

/-- An unblocked cofinal family of disjoint-closure open pairs in a compact Hausdorff space not
containing `βℕ` yields an independent family indexed by `Set ℕ`, contradicting
`¬ContainsBetaNat`. -/
private theorem shapirovskii_independent_of_unblocked [CompactSpace X] [T2Space X]
    (hnoβ : ¬ContainsBetaNat X)
    {J : Set (Stage (𝔠 : Cardinal.{u}))}
    (hJcof : ∀ α : Stage (𝔠 : Cardinal.{u}), ∃ β ∈ J, α < β)
    {V₀ : Set X} (hV₀ne : V₀.Nonempty)
    {U' W' : Stage (𝔠 : Cardinal.{u}) → Set X}
    (hdisj : ∀ β ∈ J, Disjoint (closure (U' β)) (closure (W' β)))
    (hnext : ∀ (F G : Finset (Stage (𝔠 : Cardinal.{u}))),
      Disjoint F G → (∀ β ∈ F, β ∈ J) → (∀ β ∈ G, β ∈ J) →
      (V₀ ∩ (⋂ β ∈ F, U' β) ∩ (⋂ β ∈ G, W' β)).Nonempty →
      ∃ γ : Stage (𝔠 : Cardinal.{u}), ∀ β ∈ J, γ < β →
        ((V₀ ∩ (⋂ β ∈ F, U' β) ∩ (⋂ β ∈ G, W' β)) ∩ U' β).Nonempty ∧
        ((V₀ ∩ (⋂ β ∈ F, U' β) ∩ (⋂ β ∈ G, W' β)) ∩ W' β).Nonempty) : False := by
  classical
  let Idx := Stage (𝔠 : Cardinal.{u})
  have hκ_inf : (ℵ₀ : Cardinal.{u}) ≤ 𝔠 := Cardinal.aleph0_lt_continuum.le
  obtain ⟨sel, hsel_props⟩ := shapirovskii_build_independent_sel hJcof hV₀ne hnext
  have hSetNat_le : #(ULift.{u} (Set ℕ)) ≤ #Idx := by
    rw [Cardinal.mk_uLift, Cardinal.mk_set, Cardinal.mk_nat, Cardinal.two_power_aleph0,
      Cardinal.lift_continuum, cardinal_stage]
    exact le_succ 𝔠
  obtain ⟨⟨ι, hι_inj⟩⟩ := (Cardinal.le_def _ _).1 hSetNat_le
  let A : Set ℕ → Set X := fun S ↦ closure (U' (sel (ι (ULift.up S))).val)
  let B : Set ℕ → Set X := fun S ↦ closure (W' (sel (ι (ULift.up S))).val)
  have hdisjAB : ∀ S : Set ℕ, Disjoint (A S) (B S) := fun S ↦
    hdisj (sel (ι (ULift.up S))).val (sel (ι (ULift.up S))).property
  have hind : ∀ (F G : Finset (Set ℕ)), Disjoint F G →
      ((⋂ S ∈ F, A S) ∩ (⋂ S ∈ G, B S)).Nonempty := by
    intro F G hFG
    let FinIdx : Finset Idx := F.image fun S ↦ ι (ULift.up S)
    let GinIdx : Finset Idx := G.image fun S ↦ ι (ULift.up S)
    have hFGidx : Disjoint FinIdx GinIdx := Finset.disjoint_left.2 fun ξ hξF hξG ↦ by
      rcases Finset.mem_image.1 hξF with ⟨S₁, hS₁, rfl⟩
      rcases Finset.mem_image.1 hξG with ⟨S₂, hS₂, hEq⟩
      have hSeq : S₁ = S₂ := congrArg ULift.down (hι_inj hEq.symm)
      exact Finset.disjoint_left.1 hFG hS₁ (hSeq ▸ hS₂)
    have hFin_c : #((FinIdx ∪ GinIdx : Finset Idx) : Set Idx) ≤ 𝔠 :=
      (Cardinal.mk_le_aleph0).trans hκ_inf
    obtain ⟨top, htop⟩ := exists_strict_upper_bound hκ_inf hFin_c
      (fun ξ : (FinIdx ∪ GinIdx : Finset Idx) ↦ ξ.val)
    let F' : Finset (Iio top) := FinIdx.attach.image fun ξ ↦
      ⟨ξ.val, htop ⟨ξ.val, Finset.mem_union_left _ ξ.property⟩⟩
    let G' : Finset (Iio top) := GinIdx.attach.image fun ξ ↦
      ⟨ξ.val, htop ⟨ξ.val, Finset.mem_union_right _ ξ.property⟩⟩
    have hF'G' : Disjoint F' G' := Finset.disjoint_left.2 fun a haF haG ↦ by
      rcases Finset.mem_image.1 haF with ⟨⟨ξ₁, hξ₁⟩, _, h1⟩
      rcases Finset.mem_image.1 haG with ⟨⟨ξ₂, hξ₂⟩, _, h2⟩
      have hEq : ξ₁ = ξ₂ := congrArg Subtype.val (h1.trans h2.symm)
      exact Finset.disjoint_left.1 hFGidx hξ₁ (hEq ▸ hξ₂)
    obtain ⟨x, hx⟩ := ((hsel_props top).2 F' G' hF'G').1
    refine ⟨x, mem_iInter₂.2 fun S hSF ↦ ?_, mem_iInter₂.2 fun S hSG ↦ ?_⟩
    · apply subset_closure
      have hξ : ι (ULift.up S) ∈ FinIdx := Finset.mem_image.2 ⟨S, hSF, rfl⟩
      have hmemF' : (⟨ι (ULift.up S), htop ⟨_, Finset.mem_union_left _ hξ⟩⟩ : Iio top) ∈ F' :=
        Finset.mem_image.2 ⟨⟨_, hξ⟩, Finset.mem_attach _ _, rfl⟩
      exact mem_iInter₂.1 hx.1.1.2 _ (Finset.mem_image.2 ⟨_, hmemF', rfl⟩)
    · apply subset_closure
      have hξ : ι (ULift.up S) ∈ GinIdx := Finset.mem_image.2 ⟨S, hSG, rfl⟩
      have hmemG' : (⟨ι (ULift.up S), htop ⟨_, Finset.mem_union_right _ hξ⟩⟩ : Iio top) ∈ G' :=
        Finset.mem_image.2 ⟨⟨_, hξ⟩, Finset.mem_attach _ _, rfl⟩
      exact mem_iInter₂.1 hx.1.2 _ (Finset.mem_image.2 ⟨_, hmemG', rfl⟩)
  exact hnoβ (containsBetaNat_of_independent_closed_pairs (fun _ ↦ isClosed_closure)
    (fun _ ↦ isClosed_closure) hdisjAB hind)

/-- **Šapirovskii's splitting theorem (`¬βℕ` form)**: every nonempty compact Hausdorff space not
containing a copy of `βℕ` has a point with a local `π`-base of size at most `𝔠`. -/
private theorem compact_t2_not_containsBetaNat_exists_point_piBase_le_continuum
    [CompactSpace X] [T2Space X] (hnoβ : ¬ContainsBetaNat X) [Nonempty X] :
    ∃ x : X, ∃ ℬ : Set (Set X), #ℬ ≤ 𝔠 ∧ (∀ P ∈ ℬ, IsOpen P ∧ P.Nonempty) ∧
      ∀ U : Set X, IsOpen U → x ∈ U → ∃ P ∈ ℬ, P ⊆ U := by
  classical
  by_contra hno_all
  push Not at hno_all
  let Idx := Stage (𝔠 : Cardinal.{u})
  have hκ_inf : (ℵ₀ : Cardinal.{u}) ≤ 𝔠 := Cardinal.aleph0_lt_continuum.le
  obtain ⟨nOf, UOf, WOf, hrec_props⟩ := shapirovskii_stage_sequence (X := X) hno_all
  let Atom (α : Idx) : Type u := Σ β : Iio α, ULift.{u} (Fin (nOf β.val) × Bool)
  let evalAtom {α : Idx} (a : Atom α) : Set X :=
    if a.2.down.2 then UOf a.1.val a.2.down.1 else WOf a.1.val a.2.down.1
  let 𝒱 (α : Idx) : Set (Set X) :=
    {V : Set X | V.Nonempty ∧ ∃ F : Finset (Atom α), V = ⋂ a ∈ F, evalAtom a}
  have hcof_n : ∃ n : ℕ, ∀ α : Idx, ∃ β : Idx, α < β ∧ nOf β = n := by
    by_contra hnone
    push Not at hnone
    choose b hb using hnone
    have hnat : #(ULift.{u} ℕ) ≤ 𝔠 := by
      rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]; exact hκ_inf
    obtain ⟨m, hm⟩ := exists_strict_upper_bound hκ_inf hnat (fun k : ULift.{u} ℕ ↦ b k.down)
    exact hb (nOf m) m (hm (ULift.up (nOf m))) rfl
  obtain ⟨n, hn_cof⟩ := hcof_n
  let Ueq (β : Idx) (i : Fin n) : Set X :=
    if h : nOf β = n then UOf β (i.cast h.symm) else ∅
  let Weq (β : Idx) (i : Fin n) : Set X :=
    if h : nOf β = n then WOf β (i.cast h.symm) else ∅
  have h𝒱_mono : ∀ {α₁ α₂ : Idx}, α₁ ≤ α₂ → 𝒱 α₁ ⊆ 𝒱 α₂ := by
    intro α₁ α₂ hle
    rintro V ⟨hVne, F, rfl⟩
    let emb : Atom α₁ → Atom α₂ := fun a ↦ ⟨⟨a.1.val, lt_of_lt_of_le a.1.property hle⟩, a.2⟩
    refine ⟨hVne, F.image emb, ?_⟩
    ext x
    simp only [mem_iInter, Finset.mem_image]
    exact ⟨by rintro h _ ⟨a, haF, rfl⟩; exact h a haF, fun h a haF ↦ h (emb a) ⟨a, haF, rfl⟩⟩
  have h𝒱_piece : ∀ {α₀ γ : Idx} {V₀ : Set X} (hV₀ : V₀ ∈ 𝒱 α₀) (hα₀γ : α₀ ≤ γ)
      {i₀ : Fin n} {F G : Finset Idx} (hFG : Disjoint F G)
      (hFn : ∀ β ∈ F, nOf β = n) (hGn : ∀ β ∈ G, nOf β = n)
      (hFγ : ∀ β ∈ F, β < γ) (hGγ : ∀ β ∈ G, β < γ),
      (V₀ ∩ (⋂ β ∈ F, Ueq β i₀) ∩ (⋂ β ∈ G, Weq β i₀)).Nonempty →
      V₀ ∩ (⋂ β ∈ F, Ueq β i₀) ∩ (⋂ β ∈ G, Weq β i₀) ∈ 𝒱 γ := by
    intro α₀ γ V₀ hV₀ hα₀γ i₀ F G hFG hFn hGn hFγ hGγ hPne
    rcases h𝒱_mono hα₀γ hV₀ with ⟨_, F₀, hF₀⟩
    let FU : Finset (Atom γ) := F.attach.image fun β ↦
      ⟨⟨β.val, hFγ β.val β.property⟩, ULift.up (i₀.cast (hFn β.val β.property).symm, true)⟩
    let GW : Finset (Atom γ) := G.attach.image fun β ↦
      ⟨⟨β.val, hGγ β.val β.property⟩, ULift.up (i₀.cast (hGn β.val β.property).symm, false)⟩
    refine ⟨hPne, F₀ ∪ (FU ∪ GW), ?_⟩
    ext x
    simp only [hF₀, FU, GW, mem_inter_iff, mem_iInter, Finset.mem_union, Finset.mem_image,
      Finset.mem_attach, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ a (ha₀ | ⟨β, rfl⟩ | ⟨β, rfl⟩)
      · exact h1 a ha₀
      · have hmem := h2 β.val β.property
        simpa only [evalAtom, Ueq, ↓reduceIte,
          dite_eq_left_of_eq_true (eq_true (hFn β.val β.property))] using hmem
      · have hmem := h3 β.val β.property
        simpa only [evalAtom, Weq, Bool.false_eq_true, ↓reduceIte,
          dite_eq_left_of_eq_true (eq_true (hGn β.val β.property))] using hmem
    · intro h
      refine ⟨⟨fun a ha ↦ h a (Or.inl ha), fun β hβ ↦ ?_⟩, fun β hβ ↦ ?_⟩
      · have hmem := h _ (Or.inr (Or.inl ⟨⟨β, hβ⟩, rfl⟩))
        simpa only [evalAtom, Ueq, ↓reduceIte,
          dite_eq_left_of_eq_true (eq_true (hFn β hβ))] using hmem
      · have hmem := h _ (Or.inr (Or.inr ⟨⟨β, hβ⟩, rfl⟩))
        simpa only [evalAtom, Weq, Bool.false_eq_true, ↓reduceIte,
          dite_eq_left_of_eq_true (eq_true (hGn β hβ))] using hmem
  have hMain : ∀ (k : ℕ) (E : Finset (Fin n)), E.card = k →
      ∀ (α₀ : Idx) (V₀ : Set X), V₀ ∈ 𝒱 α₀ →
      ∀ (J : Set Idx), (∀ β ∈ J, nOf β = n) →
        (∀ α : Idx, ∃ β ∈ J, α < β) →
        (∀ β ∈ J, α₀ < β ∧ V₀ ⊆ ⋃ i ∈ E, Ueq β i) → False := by
    intro k
    induction k with
    | zero =>
      intro E hE α₀ V₀ hV₀ J _ hJcof hJcov
      obtain ⟨β, hβJ, _⟩ := hJcof α₀
      obtain ⟨x, hxV₀⟩ := hV₀.1
      have hmem := (hJcov β hβJ).2 hxV₀
      rw [Finset.card_eq_zero.1 hE] at hmem
      simp at hmem
    | succ k ih =>
      intro E hE α₀ V₀ hV₀ J hJn hJcof hJcov
      obtain ⟨i₀, hi₀E⟩ := Finset.card_pos.1 (show 0 < E.card by omega)
      let U' : Idx → Set X := fun β ↦ Ueq β i₀
      let W' : Idx → Set X := fun β ↦ Weq β i₀
      let Piece (F G : Finset Idx) : Set X := V₀ ∩ (⋂ β ∈ F, U' β) ∩ (⋂ β ∈ G, W' β)
      by_cases hblock : ∃ (F G : Finset Idx),
          Disjoint F G ∧ (∀ β ∈ F, β ∈ J) ∧ (∀ β ∈ G, β ∈ J) ∧ (Piece F G).Nonempty ∧
          ∀ α : Idx, ∃ β ∈ J, α < β ∧ Piece F G ∩ U' β = ∅
      · rcases hblock with ⟨F, G, hFG, hFJ, hGJ, hPne, hPcof⟩
        have hScard : #((F ∪ G : Finset Idx) : Set Idx) ≤ 𝔠 := (Cardinal.mk_le_aleph0).trans hκ_inf
        obtain ⟨α₁', hα₁'⟩ := exists_strict_upper_bound hκ_inf hScard
          (fun β : (F ∪ G : Finset Idx) ↦ β.val)
        obtain ⟨α₁, hα₁⟩ := exists_later hκ_inf (max α₀ α₁')
        have hα₀_lt : α₀ < α₁ := lt_of_le_of_lt (le_max_left _ _) hα₁
        have hS_lt : ∀ β ∈ F ∪ G, β < α₁ := fun β hβ ↦
          lt_of_lt_of_le (hα₁' ⟨β, hβ⟩) ((le_max_right _ _).trans hα₁.le)
        have hP_in_𝒱 : Piece F G ∈ 𝒱 α₁ :=
          h𝒱_piece hV₀ hα₀_lt.le hFG (fun β hβ ↦ hJn β (hFJ β hβ)) (fun β hβ ↦ hJn β (hGJ β hβ))
            (fun β hβ ↦ hS_lt β (Finset.mem_union_left _ hβ))
            (fun β hβ ↦ hS_lt β (Finset.mem_union_right _ hβ)) hPne
        let J₁ : Set Idx := {β ∈ J | α₁ < β ∧ Piece F G ∩ U' β = ∅}
        have hJ₁cof : ∀ α : Idx, ∃ β ∈ J₁, α < β := fun α ↦ by
          obtain ⟨β, hβJ, hβgt, hβdisj⟩ := hPcof (max α α₁)
          exact ⟨β, ⟨hβJ, lt_of_le_of_lt (le_max_right _ _) hβgt, hβdisj⟩,
            lt_of_le_of_lt (le_max_left _ _) hβgt⟩
        have hJ₁cov : ∀ β ∈ J₁, α₁ < β ∧ Piece F G ⊆ ⋃ i ∈ E.erase i₀, Ueq β i := by
          intro β ⟨hβJ, hβgt, hβdisj⟩
          refine ⟨hβgt, fun x hxP ↦ ?_⟩
          rcases mem_iUnion₂.1 ((hJcov β hβJ).2 hxP.1.1) with ⟨i, hiE, hxi⟩
          have hine : i ≠ i₀ := by
            rintro rfl
            have : x ∈ Piece F G ∩ U' β := ⟨hxP, hxi⟩
            rw [hβdisj] at this; exact this
          exact mem_iUnion₂.2 ⟨i, Finset.mem_erase.2 ⟨hine, hiE⟩, hxi⟩
        exact ih (E.erase i₀) (by rw [Finset.card_erase_of_mem hi₀E, hE]; omega)
          α₁ (Piece F G) hP_in_𝒱 J₁ (fun β hβ ↦ hJn β hβ.1) hJ₁cof hJ₁cov
      · push Not at hblock
        have hdisjJ : ∀ β ∈ J, Disjoint (closure (U' β)) (closure (W' β)) := fun β hβ ↦ by
          have hβn := hJn β hβ
          simpa only [U', W', Ueq, Weq, dite_eq_left_of_eq_true (eq_true hβn)] using
            (hrec_props β).2.2.1 (i₀.cast hβn.symm)
        have hnext : ∀ (F G : Finset Idx), Disjoint F G → (∀ β ∈ F, β ∈ J) → (∀ β ∈ G, β ∈ J) →
            (Piece F G).Nonempty →
            ∃ γ : Idx, ∀ β ∈ J, γ < β →
              (Piece F G ∩ U' β).Nonempty ∧ (Piece F G ∩ W' β).Nonempty := by
          intro F G hFG hFJ hGJ hPne
          obtain ⟨γ₀, hγ₀⟩ := hblock F G hFG hFJ hGJ hPne
          have hScard : #((F ∪ G : Finset Idx) : Set Idx) ≤ 𝔠 :=
            (Cardinal.mk_le_aleph0).trans hκ_inf
          obtain ⟨γ₁, hγ₁⟩ := exists_strict_upper_bound hκ_inf hScard
            (fun β : (F ∪ G : Finset Idx) ↦ β.val)
          obtain ⟨γ, hγ⟩ := exists_later hκ_inf (max (max α₀ γ₀) γ₁)
          have hα₀γ : α₀ < γ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hγ
          have hγ₀γ : γ₀ < γ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hγ
          have hSγ : ∀ β ∈ F ∪ G, β < γ := fun β hβ ↦
            lt_of_lt_of_le (hγ₁ ⟨β, hβ⟩) ((le_max_right _ _).trans hγ.le)
          refine ⟨γ, fun β hβJ hγβ ↦ ⟨hγ₀ β hβJ (hγ₀γ.trans hγβ), ?_⟩⟩
          have hP_in := h𝒱_piece hV₀ (hα₀γ.trans hγβ).le hFG
            (fun δ hδ ↦ hJn δ (hFJ δ hδ)) (fun δ hδ ↦ hJn δ (hGJ δ hδ))
            (fun δ hδ ↦ (hSγ δ (Finset.mem_union_left _ hδ)).trans hγβ)
            (fun δ hδ ↦ (hSγ δ (Finset.mem_union_right _ hδ)).trans hγβ) hPne
          rcases hP_in with ⟨hPne', Fatom, hFatom⟩
          have hβn := hJn β hβJ
          have hW : (Piece F G ∩ WOf β (i₀.cast hβn.symm)).Nonempty := by
            dsimp only [Piece, U', W']
            rw [hFatom]
            exact (hrec_props β).2.2.2.2 Fatom (hFatom ▸ hPne') (i₀.cast hβn.symm)
          simpa only [W', Weq, dite_eq_left_of_eq_true (eq_true hβn)] using hW
        exact shapirovskii_independent_of_unblocked hnoβ hJcof hV₀.1 hdisjJ hnext
  obtain ⟨α₀⟩ := nonempty_stage hκ_inf
  have huniv_in : (Set.univ : Set X) ∈ 𝒱 α₀ := ⟨univ_nonempty, ∅, by simp⟩
  let J₀ : Set Idx := {β | α₀ < β ∧ nOf β = n}
  have hJ₀cof : ∀ α : Idx, ∃ β ∈ J₀, α < β := fun α ↦ by
    obtain ⟨β, hβgt, hβn⟩ := hn_cof (max α α₀)
    exact ⟨β, ⟨lt_of_le_of_lt (le_max_right _ _) hβgt, hβn⟩,
      lt_of_le_of_lt (le_max_left _ _) hβgt⟩
  have hJ₀cov : ∀ β ∈ J₀, α₀ < β ∧
      (Set.univ : Set X) ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin n)), Ueq β i := by
    intro β ⟨hβgt, hβn⟩
    refine ⟨hβgt, fun x _ ↦ ?_⟩
    have hx : x ∈ ⋃ i : Fin (nOf β), UOf β i := (hrec_props β).2.2.2.1.symm ▸ mem_univ x
    rcases mem_iUnion.1 hx with ⟨i, hi⟩
    refine mem_iUnion₂.2 ⟨i.cast hβn, Finset.mem_univ _, ?_⟩
    have hcast : (i.cast hβn).cast hβn.symm = i := Fin.ext rfl
    simpa only [Ueq, dite_eq_left_of_eq_true (eq_true hβn), hcast] using hi
  exact hMain n Finset.univ (Finset.card_fin n) α₀ Set.univ huniv_in J₀
    (fun _ hβ ↦ hβ.2) hJ₀cof hJ₀cov

/-- In a compact Hausdorff space not containing `βℕ`, the points with a local `π`-base of
cardinality at most `𝔠` form a dense subset. -/
private theorem compact_t2_not_containsBetaNat_dense_piBase_le_continuum
    [CompactSpace X] [T2Space X] (hnoβ : ¬ContainsBetaNat X) :
    ∃ Y : Set X, Dense Y ∧
      ∀ p : Y, ∃ ℬ : Set (Set X), #ℬ ≤ 𝔠 ∧ (∀ P ∈ ℬ, IsOpen P ∧ P.Nonempty) ∧
        ∀ U : Set X, IsOpen U → p.val ∈ U → ∃ P ∈ ℬ, P ⊆ U := by
  classical
  let Y : Set X := {p : X | ∃ ℬ : Set (Set X), #ℬ ≤ 𝔠 ∧ (∀ P ∈ ℬ, IsOpen P ∧ P.Nonempty) ∧
    ∀ U : Set X, IsOpen U → p ∈ U → ∃ P ∈ ℬ, P ⊆ U}
  refine ⟨Y, ?_, fun p ↦ p.property⟩
  rw [dense_iff_inter_open]
  intro U hUo hUne
  obtain ⟨x₀, hx₀U⟩ := hUne
  obtain ⟨K, hKnhds, hKc, hKU⟩ := exists_mem_nhds_isClosed_subset (hUo.mem_nhds hx₀U)
  obtain ⟨V, hVK, hVo, hx₀V⟩ := mem_nhds_iff.1 hKnhds
  let F : Set X := closure V
  have hFc : IsClosed F := isClosed_closure
  have hFU : F ⊆ U := (closure_minimal hVK hKc).trans hKU
  have : CompactSpace F := isCompact_iff_compactSpace.1 hFc.isCompact
  have hnoβF : ¬ContainsBetaNat F := fun ⟨f, hf⟩ ↦
    hnoβ ⟨⟨Subtype.val ∘ f, IsEmbedding.subtypeVal.comp hf⟩⟩
  have : Nonempty F := ⟨⟨x₀, subset_closure hx₀V⟩⟩
  obtain ⟨p, ℬF, hℬFcard, hℬFo, hℬFbase⟩ :=
    compact_t2_not_containsBetaNat_exists_point_piBase_le_continuum (X := F) hnoβF
  have hopenF : ∀ P : ℬF, ∃ O : Set X, IsOpen O ∧ Subtype.val ⁻¹' O = P.val := fun P ↦
    isOpen_induced_iff.1 (hℬFo P.val P.property).1
  choose Oof hOof hPeq using hopenF
  let ℬX : Set (Set X) := range fun P : ℬF ↦ Oof P ∩ V
  refine ⟨p.val, hFU p.property, ℬX, Cardinal.mk_range_le.trans hℬFcard, ?_, ?_⟩
  · rintro _ ⟨P, rfl⟩
    refine ⟨(hOof P).inter hVo, ?_⟩
    obtain ⟨⟨z, hzF⟩, hzP⟩ := (hℬFo P.val P.property).2
    have hzO : z ∈ Oof P := by
      have : (⟨z, hzF⟩ : F) ∈ Subtype.val ⁻¹' Oof P := (hPeq P).symm ▸ hzP
      exact this
    exact mem_closure_iff.1 hzF (Oof P) (hOof P) hzO
  · intro W hWo hpW
    have hWF_open : IsOpen (Subtype.val ⁻¹' W : Set F) := hWo.preimage continuous_subtype_val
    obtain ⟨P, hPℬ, hPW⟩ := hℬFbase (Subtype.val ⁻¹' W) hWF_open hpW
    refine ⟨Oof ⟨P, hPℬ⟩ ∩ V, ⟨⟨P, hPℬ⟩, rfl⟩, fun z ⟨hzO, hzV⟩ ↦ ?_⟩
    have hzF : z ∈ F := subset_closure hzV
    have hzP : (⟨z, hzF⟩ : F) ∈ P := by
      change (⟨z, hzF⟩ : F) ∈ (⟨P, hPℬ⟩ : ℬF).val
      rw [← hPeq ⟨P, hPℬ⟩]
      exact hzO
    exact hPW hzP

/-- **Charlesworth–Šapirovskii density bound (dense `π`-character `≤ 𝔠` form)**: a regular ccc
space with a dense set of points of local `π`-character at most `𝔠` has a dense subset of
cardinality at most `𝔠`. -/
private theorem regular_ccc_densePiBase_exists_dense [RegularSpace X]
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable)
    {Y : Set X} (hYd : Dense Y)
    (hpi : ∀ p : Y, ∃ ℬ : Set (Set X), #ℬ ≤ 𝔠 ∧ (∀ P ∈ ℬ, IsOpen P ∧ P.Nonempty) ∧
      ∀ U : Set X, IsOpen U → p.val ∈ U → ∃ P ∈ ℬ, P ⊆ U) :
    ∃ D ⊆ Y, #D ≤ 𝔠 ∧ Dense D := by
  classical
  choose ℬ hℬcard hℬo hℬbase using hpi
  have hΩ₁ : Cardinal.lift.{u, 0} #OmegaOne ≤ (𝔠 : Cardinal.{u}) := by
    have h0 : #OmegaOne ≤ (𝔠 : Cardinal.{0}) := by
      have hmk : #OmegaOne = Cardinal.aleph 1 := by
        change #(ω₁ : Ordinal.{0}).ToType = _
        rw [Cardinal.mk_toType, Ordinal.card_omega]
      rw [hmk]
      exact Cardinal.aleph_one_le_continuum
    have h1 := Cardinal.lift_le.{u, 0}.2 h0
    rwa [Cardinal.lift_continuum] at h1
  let pickOut : Set X → Set X := fun W ↦
    if h : closure W ≠ Set.univ then
      {Classical.choose (hYd.inter_open_nonempty (closure W)ᶜ isClosed_closure.isOpen_compl
        (nonempty_compl.2 h))}
    else ∅
  have hpick_sub : ∀ W : Set X, pickOut W ⊆ Y := fun W ↦ by
    dsimp only [pickOut]
    split_ifs with h
    · exact singleton_subset_iff.2 (Classical.choose_spec
        (hYd.inter_open_nonempty (closure W)ᶜ isClosed_closure.isOpen_compl
          (nonempty_compl.2 h))).2
    · exact empty_subset Y
  let stepA : Set X → Set X := fun S ↦
    let 𝒱 : Set (Set X) := ⋃ p : {p : Y // p.val ∈ S}, ℬ p.val
    S ∪ ⋃ f : ULift.{u} ℕ → Option 𝒱,
      pickOut (⋃ n : ULift.{u} ℕ, match f n with | some P => P.val | none => ∅)
  let A : OmegaOne → Set X :=
    wellFounded_lt.fix fun α rec ↦ stepA (⋃ β : Iio α, rec β.val β.property)
  have hA_eq : ∀ α : OmegaOne, A α = stepA (⋃ β : Iio α, A β.val) := fun α ↦ by
    dsimp only [A]; rw [WellFounded.fix_eq]
  have hA_sub : ∀ α : OmegaOne, A α ⊆ Y := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      rw [hA_eq α]
      refine union_subset (iUnion_subset fun β ↦ ih β.val β.property) ?_
      exact iUnion_subset fun _ ↦ hpick_sub _
  have hA_card : ∀ α : OmegaOne, #(A α) ≤ 𝔠 := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      rw [hA_eq α]
      set S : Set X := ⋃ β : Iio α, A β.val
      have hIio : Cardinal.lift.{u, 0} #(Iio α) ≤ (𝔠 : Cardinal.{u}) := by
        have h0 : #(Iio α) ≤ (ℵ₀ : Cardinal.{0}) :=
          Cardinal.le_aleph0_iff_set_countable.2 (OmegaOne.countable_Iio α)
        have h1 : Cardinal.lift.{u, 0} #(Iio α) ≤ (ℵ₀ : Cardinal.{u}) := by
          simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{u, 0}.2 h0
        exact h1.trans Cardinal.aleph0_lt_continuum.le
      have hScard : #S ≤ 𝔠 :=
        mk_iUnion_le_continuum_of_lift hIio (fun β : Iio α ↦ A β.val) fun β ↦ ih β.val β.property
      set 𝒱 : Set (Set X) := ⋃ p : {p : Y // p.val ∈ S}, ℬ p.val
      have hSubCard : #{p : Y // p.val ∈ S} ≤ 𝔠 := by
        let φ : {p : Y // p.val ∈ S} → S := fun p ↦ ⟨p.val.val, p.property⟩
        have hinj : Injective φ := fun a b h ↦
          Subtype.ext (Subtype.ext (congrArg (Subtype.val : S → X) h))
        exact (Cardinal.mk_le_of_injective hinj).trans hScard
      have h𝒱card : #𝒱 ≤ 𝔠 := by
        calc
          #𝒱 ≤ Cardinal.sum (fun p : {p : Y // p.val ∈ S} ↦ #(ℬ p.val)) :=
            Cardinal.mk_iUnion_le_sum_mk
          _ ≤ Cardinal.sum (fun _ : {p : Y // p.val ∈ S} ↦ (𝔠 : Cardinal.{u})) :=
            Cardinal.sum_le_sum _ _ fun p ↦ hℬcard p.val
          _ = #{p : Y // p.val ∈ S} * 𝔠 := by simp
          _ ≤ 𝔠 * 𝔠 := mul_le_mul' hSubCard le_rfl
          _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le
      have hFun : #(ULift.{u} ℕ → Option 𝒱) ≤ 𝔠 := mk_arrow_nat_option_le_continuum h𝒱card
      have hpick_le : ∀ W : Set X, #(pickOut W) ≤ (1 : Cardinal.{u}) := fun W ↦ by
        dsimp only [pickOut]; split_ifs <;> simp
      calc
        #(stepA S) ≤ #S + #(⋃ f : ULift.{u} ℕ → Option 𝒱,
            pickOut (⋃ n : ULift.{u} ℕ, match f n with | some P => P.val | none => ∅)) :=
          Cardinal.mk_union_le _ _
        _ ≤ 𝔠 + Cardinal.sum (fun f : ULift.{u} ℕ → Option 𝒱 ↦
            #(pickOut (⋃ n : ULift.{u} ℕ, match f n with | some P => P.val | none => ∅))) :=
          add_le_add hScard Cardinal.mk_iUnion_le_sum_mk
        _ ≤ 𝔠 + Cardinal.sum (fun _ : ULift.{u} ℕ → Option 𝒱 ↦ (1 : Cardinal.{u})) :=
          add_le_add le_rfl (Cardinal.sum_le_sum _ _ fun _ ↦ hpick_le _)
        _ = 𝔠 + #(ULift.{u} ℕ → Option 𝒱) := by simp
        _ ≤ 𝔠 + 𝔠 := add_le_add le_rfl hFun
        _ = 𝔠 := Cardinal.add_eq_self Cardinal.aleph0_lt_continuum.le
  let D : Set X := ⋃ α : OmegaOne, A α
  have hDY : D ⊆ Y := iUnion_subset hA_sub
  have hDcard : #D ≤ 𝔠 := mk_iUnion_le_continuum_of_lift hΩ₁ A hA_card
  refine ⟨D, hDY, hDcard, ?_⟩
  rw [dense_iff_closure_eq]
  by_contra hne
  obtain ⟨y, hy⟩ := nonempty_compl.2 hne
  obtain ⟨K, hKnhds, hKc, hKsub⟩ :=
    exists_mem_nhds_isClosed_subset (isClosed_closure.isOpen_compl.mem_nhds hy)
  obtain ⟨R, hRK, hRo, hyR⟩ := mem_nhds_iff.1 hKnhds
  have hclR : closure R ⊆ (closure D)ᶜ := (closure_minimal hRK hKc).trans hKsub
  let 𝒰 : Set (Set X) := {P : Set X | (∃ p : Y, p.val ∈ D ∧ P ∈ ℬ p) ∧ Disjoint P R}
  have h𝒰o : ∀ P ∈ 𝒰, IsOpen P := fun P ⟨⟨p, _, hP⟩, _⟩ ↦ (hℬo p P hP).1
  obtain ⟨𝒞, h𝒞𝒰, h𝒞c, h𝒞dense⟩ := ccc_exists_countable_dense_subfamily hccc h𝒰o
  have h𝒞pick : ∀ P : 𝒞, ∃ β : OmegaOne, ∃ p : Y, p.val ∈ A β ∧ P.val ∈ ℬ p := fun P ↦ by
    rcases (h𝒞𝒰 P.property).1 with ⟨p, hpD, hPp⟩
    rcases mem_iUnion.1 hpD with ⟨β, hpβ⟩
    exact ⟨β, p, hpβ, hPp⟩
  choose βof pof hpof hPof using h𝒞pick
  have : Countable 𝒞 := h𝒞c.to_subtype
  obtain ⟨m, hm⟩ := OmegaOne.bddAbove_of_countable (countable_range βof)
  obtain ⟨α, hα⟩ := exists_gt m
  set Sα : Set X := ⋃ β : Iio α, A β.val
  set 𝒱α : Set (Set X) := ⋃ p : {p : Y // p.val ∈ Sα}, ℬ p.val
  have h𝒞sub : 𝒞 ⊆ 𝒱α := fun P hP ↦ by
    have hlt : βof ⟨P, hP⟩ < α := lt_of_le_of_lt (hm ⟨⟨P, hP⟩, rfl⟩) hα
    have hpSα : (pof ⟨P, hP⟩).val ∈ Sα := mem_iUnion.2 ⟨⟨βof ⟨P, hP⟩, hlt⟩, hpof ⟨P, hP⟩⟩
    exact mem_iUnion.2 ⟨⟨pof ⟨P, hP⟩, hpSα⟩, hPof ⟨P, hP⟩⟩
  have hf_ex : ∃ f : ULift.{u} ℕ → Option 𝒱α,
      (⋃ n : ULift.{u} ℕ, match f n with | some P => P.val | none => ∅) = ⋃₀ 𝒞 := by
    by_cases h𝒞ne : 𝒞.Nonempty
    · have : Nonempty 𝒞 := h𝒞ne.to_subtype
      obtain ⟨enum, henum⟩ := exists_surjective_nat 𝒞
      refine ⟨fun n ↦ some ⟨(enum n.down).val, h𝒞sub (enum n.down).property⟩, ?_⟩
      ext z
      simp only [mem_iUnion, mem_sUnion]
      constructor
      · rintro ⟨n, hz⟩
        exact ⟨(enum n.down).val, (enum n.down).property, hz⟩
      · rintro ⟨P, hP𝒞, hzP⟩
        obtain ⟨k, hk⟩ := henum ⟨P, hP𝒞⟩
        exact ⟨ULift.up k, by rwa [congrArg Subtype.val hk]⟩
    · have h𝒞e : 𝒞 = ∅ := not_nonempty_iff_eq_empty.1 h𝒞ne
      subst h𝒞e
      exact ⟨fun _ ↦ none, by simp⟩
  obtain ⟨f, hfEq⟩ := hf_ex
  have hnot_univ : closure (⋃₀ 𝒞) ≠ Set.univ := by
    intro huniv
    have hycl : y ∈ closure (⋃₀ 𝒞) := huniv ▸ mem_univ y
    obtain ⟨z, hzR, hz𝒞⟩ := mem_closure_iff.1 hycl R hRo hyR
    rcases mem_sUnion.1 hz𝒞 with ⟨P, hP𝒞, hzP⟩
    exact (disjoint_left.1 (h𝒞𝒰 hP𝒞).2) hzP hzR
  let hwy := hYd.inter_open_nonempty (closure (⋃₀ 𝒞))ᶜ isClosed_closure.isOpen_compl
    (nonempty_compl.2 hnot_univ)
  let w : X := Classical.choose hwy
  have hw_not : w ∉ closure (⋃₀ 𝒞) := (Classical.choose_spec hwy).1
  have hwY : w ∈ Y := (Classical.choose_spec hwy).2
  have hwA : w ∈ A α := by
    rw [hA_eq α]
    right
    refine mem_iUnion.2 ⟨f, ?_⟩
    change w ∈ pickOut (⋃ n : ULift.{u} ℕ, match f n with | some P => P.val | none => ∅)
    simp only [hfEq, pickOut, dite_eq_left_of_eq_true (eq_true hnot_univ), mem_singleton_iff]
    rfl
  have hwD : w ∈ D := mem_iUnion.2 ⟨α, hwA⟩
  have hw_notR : w ∉ closure R := fun h ↦ (hclR h) (subset_closure hwD)
  let O : Set X := (closure R)ᶜ ∩ (closure (⋃₀ 𝒞))ᶜ
  have hOo : IsOpen O := isClosed_closure.isOpen_compl.inter isClosed_closure.isOpen_compl
  obtain ⟨P, hPℬ, hPO⟩ := hℬbase ⟨w, hwY⟩ O hOo ⟨hw_notR, hw_not⟩
  have hP𝒰 : P ∈ 𝒰 :=
    ⟨⟨⟨w, hwY⟩, hwD, hPℬ⟩, disjoint_left.2 fun z hzP hzR ↦ (hPO hzP).1 (subset_closure hzR)⟩
  obtain ⟨z, hzP⟩ := (hℬo ⟨w, hwY⟩ P hPℬ).2
  have hzcl : z ∈ closure (⋃₀ 𝒞) := h𝒞dense (mem_sUnion.2 ⟨P, hP𝒰, hzP⟩)
  exact (hPO hzP).2 hzcl

/-- **Šapirovskii's theorem (`¬βℕ` form)**: every compact Hausdorff ccc space not containing a
topological copy of `βℕ` has weight at most `𝔠`. -/
theorem compact_t2_ccc_not_containsBetaNat_weightAtMostContinuum [CompactSpace X] [T2Space X]
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable)
    (hnoβ : ¬ContainsBetaNat X) : WeightAtMostContinuum X := by
  classical
  obtain ⟨Y, hYd, hpi⟩ := compact_t2_not_containsBetaNat_dense_piBase_le_continuum (X := X) hnoβ
  obtain ⟨D, hDY, hDcard, hDd⟩ := regular_ccc_densePiBase_exists_dense hccc hYd hpi
  choose ℬ hℬcard hℬo hℬbase using hpi
  have hnat : #(ULift.{u} ℕ) = (ℵ₀ : Cardinal.{u}) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
  let ℬall : Set (Set X) := ⋃ p : D, ℬ ⟨p.val, hDY p.property⟩
  have hℬall_card : #ℬall ≤ 𝔠 := by
    calc
      #ℬall ≤ Cardinal.sum (fun p : D ↦ #(ℬ ⟨p.val, hDY p.property⟩)) :=
        Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : D ↦ (𝔠 : Cardinal.{u})) :=
        Cardinal.sum_le_sum _ _ fun p ↦ hℬcard ⟨p.val, hDY p.property⟩
      _ = #D * 𝔠 := by simp
      _ ≤ 𝔠 * 𝔠 := mul_le_mul' hDcard le_rfl
      _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le
  let regOpen : (ULift.{u} ℕ → Option ℬall) → Set X := fun f ↦
    interior (closure (⋃ n : ULift.{u} ℕ, match f n with | some P => P.val | none => ∅))
  have hOpt : #(Option ℬall) ≤ 𝔠 := by
    rw [Cardinal.mk_option]
    calc
      #ℬall + 1 ≤ 𝔠 + 𝔠 :=
        add_le_add hℬall_card (one_le_aleph0.trans Cardinal.aleph0_lt_continuum.le)
      _ = 𝔠 := Cardinal.add_eq_self Cardinal.aleph0_lt_continuum.le
  have hRanCard : #(range regOpen) ≤ 𝔠 := by
    calc
      #(range regOpen) ≤ #(ULift.{u} ℕ → Option ℬall) := Cardinal.mk_range_le
      _ = #(Option ℬall) ^ #(ULift.{u} ℕ) := by
        rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
      _ = #(Option ℬall) ^ (ℵ₀ : Cardinal.{u}) := by rw [hnat]
      _ ≤ 𝔠 ^ (ℵ₀ : Cardinal.{u}) := Cardinal.power_le_power_right hOpt
      _ = (2 ^ (ℵ₀ : Cardinal.{u})) ^ (ℵ₀ : Cardinal.{u}) := by rw [Cardinal.two_power_aleph0]
      _ = 2 ^ ((ℵ₀ : Cardinal.{u}) * ℵ₀) := by rw [← Cardinal.power_mul]
      _ = 2 ^ (ℵ₀ : Cardinal.{u}) := by rw [Cardinal.mul_eq_self le_rfl]
      _ = 𝔠 := Cardinal.two_power_aleph0
  refine ⟨range regOpen, isTopologicalBasis_of_isOpen_of_nhds ?_ ?_, hRanCard⟩
  · rintro _ ⟨f, rfl⟩; exact isOpen_interior
  · intro x U hxU hUo
    obtain ⟨K, hKnhds, hKc, hKU⟩ := exists_mem_nhds_isClosed_subset (hUo.mem_nhds hxU)
    obtain ⟨V, hVK, hVo, hxV⟩ := mem_nhds_iff.1 hKnhds
    have hclV : closure V ⊆ U := (closure_minimal hVK hKc).trans hKU
    let 𝒰 : Set (Set X) := {P ∈ ℬall | P ⊆ V}
    have h𝒰o : ∀ P ∈ 𝒰, IsOpen P := fun P ⟨hP, _⟩ ↦ by
      rcases mem_iUnion.1 hP with ⟨d, hd⟩
      exact (hℬo ⟨d.val, hDY d.property⟩ P hd).1
    obtain ⟨𝒞, h𝒞𝒰, h𝒞c, h𝒞dense⟩ := ccc_exists_countable_dense_subfamily hccc h𝒰o
    have hclEq : closure (⋃₀ 𝒞) = closure V := by
      apply Subset.antisymm
      · exact closure_minimal (sUnion_subset fun P hP ↦ (h𝒞𝒰 hP).2.trans subset_closure)
          isClosed_closure
      · refine closure_minimal (fun y hyV ↦ ?_) isClosed_closure
        rw [mem_closure_iff]
        intro O hOo hyO
        obtain ⟨d, ⟨hdO, hdV⟩, hdD⟩ :=
          hDd.inter_open_nonempty (O ∩ V) (hOo.inter hVo) ⟨y, hyO, hyV⟩
        obtain ⟨P, hPℬ, hPOV⟩ := hℬbase ⟨d, hDY hdD⟩ (O ∩ V) (hOo.inter hVo) ⟨hdO, hdV⟩
        obtain ⟨z, hzP⟩ := (hℬo ⟨d, hDY hdD⟩ P hPℬ).2
        have hzcl : z ∈ closure (⋃₀ 𝒞) :=
          h𝒞dense (mem_sUnion.2 ⟨P, ⟨mem_iUnion.2 ⟨⟨d, hdD⟩, hPℬ⟩, hPOV.trans inter_subset_right⟩,
            hzP⟩)
        exact mem_closure_iff.1 hzcl O hOo (hPOV hzP).1
    have hf_ex : ∃ f : ULift.{u} ℕ → Option ℬall,
        (⋃ n : ULift.{u} ℕ, match f n with | some P => P.val | none => ∅) = ⋃₀ 𝒞 := by
      by_cases h𝒞ne : 𝒞.Nonempty
      · have : Countable 𝒞 := h𝒞c.to_subtype
        have : Nonempty 𝒞 := h𝒞ne.to_subtype
        obtain ⟨enum, henum⟩ := exists_surjective_nat 𝒞
        refine ⟨fun n ↦ some ⟨(enum n.down).val, (h𝒞𝒰 (enum n.down).property).1⟩, ?_⟩
        ext z
        simp only [mem_iUnion, mem_sUnion]
        constructor
        · rintro ⟨n, hz⟩
          exact ⟨(enum n.down).val, (enum n.down).property, hz⟩
        · rintro ⟨P, hP𝒞, hzP⟩
          obtain ⟨k, hk⟩ := henum ⟨P, hP𝒞⟩
          exact ⟨ULift.up k, by rwa [congrArg Subtype.val hk]⟩
      · have h𝒞e : 𝒞 = ∅ := not_nonempty_iff_eq_empty.1 h𝒞ne
        subst h𝒞e
        exact ⟨fun _ ↦ none, by simp⟩
    obtain ⟨f, hfEq⟩ := hf_ex
    refine ⟨regOpen f, ⟨f, rfl⟩, ?_, ?_⟩
    · change x ∈ interior (closure _)
      rw [hfEq, hclEq]
      exact interior_maximal subset_closure hVo hxV
    · change interior (closure _) ⊆ U
      rw [hfEq, hclEq]
      exact interior_subset.trans hclV

/-- **Šapirovskii's theorem for sequentially compact ccc spaces**: every compact Hausdorff
sequentially compact space with the countable chain condition has weight at most `𝔠`. -/
theorem compact_t2_seqCompact_ccc_weightAtMostContinuum [CompactSpace X] [T2Space X]
    [SeqCompactSpace X]
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable) : WeightAtMostContinuum X :=
  compact_t2_ccc_not_containsBetaNat_weightAtMostContinuum hccc
    (fun hβ ↦ containsBetaNat_t2_not_seqCompact (X := X) (h := hβ) inferInstance)

/-- **Arhangel'skii–Šapirovskii theorem**: every compact Hausdorff radial space with the countable
chain condition has cardinality at most `𝔠`. -/
theorem compact_t2_radial_ccc_cardAtMostContinuum [CompactSpace X] [T2Space X] [RadialSpace X]
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable) : #X ≤ 𝔠 := by
  have : SeqCompactSpace X := radial_compact_t2_seqCompact
  have hnoβ : ¬ContainsBetaNat X := fun hβ ↦
    containsBetaNat_t2_not_seqCompact (X := X) (h := hβ) inferInstance
  obtain ⟨Y, hYd, hpi⟩ := compact_t2_not_containsBetaNat_dense_piBase_le_continuum (X := X) hnoβ
  obtain ⟨D, _, hDcard, hDd⟩ := regular_ccc_densePiBase_exists_dense hccc hYd hpi
  calc
    #X ≤ (max (ℵ₀ : Cardinal.{u}) #D) ^ (ℵ₀ : Cardinal.{u}) :=
      regular_t2_radial_ccc_card_le_density_pow_aleph0 hccc hDd
    _ ≤ 𝔠 ^ (ℵ₀ : Cardinal.{u}) :=
      Cardinal.power_le_power_right (max_le Cardinal.aleph0_lt_continuum.le hDcard)
    _ = (2 ^ (ℵ₀ : Cardinal.{u})) ^ (ℵ₀ : Cardinal.{u}) := by rw [Cardinal.two_power_aleph0]
    _ = 2 ^ ((ℵ₀ : Cardinal.{u}) * ℵ₀) := by rw [← Cardinal.power_mul]
    _ = 2 ^ (ℵ₀ : Cardinal.{u}) := by rw [Cardinal.mul_eq_self le_rfl]
    _ = 𝔠 := Cardinal.two_power_aleph0

end ShapirovskiiRadialCCC

end TopologyByExample.CompactHausdorff
