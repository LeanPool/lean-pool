/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Order.Compact
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffCore
public import LeanPool.TopologyByExample.Theorems.OmegaBounded

/-!
# Paracompactness, ccc, perfect normality, and compact linearly ordered spaces

This file proves four ZFC implications in the structure theory of paracompact and compact linearly
ordered topological spaces:

* `TopologyByExample.CompactHausdorff.paracompact_ccc_lindelof`: every paracompact space satisfying
  the countable chain condition is Lindelöf.
* `TopologyByExample.CompactHausdorff.hereditarilyParacompact_ccc_normal_t1_perfectlyNormal`:
  every hereditarily paracompact normal `T₁` space satisfying the countable chain condition is
  perfectly normal.
* `TopologyByExample.CompactHausdorff`
  `.compact_linearlyOrderable_firstCountable_hereditarilyParacompact`:
  every compact first-countable linearly orderable space is hereditarily paracompact.
* `TopologyByExample.CompactHausdorff`
  `.compact_linearlyOrderable_hereditarilyParacompact_firstCountable`:
  every compact hereditarily paracompact linearly orderable space is first countable.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function

namespace TopologyByExample.CompactHausdorff

universe u

/-! ### Paracompact spaces with the countable chain condition -/

/-- Every paracompact space satisfying the countable chain condition is Lindelöf. -/
theorem paracompact_ccc_lindelof {X : Type u} [TopologicalSpace X] [ParacompactSpace X]
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable) :
    LindelofSpace X :=
  TopologyByExample.lindelofSpace_of_paracompactSpace_of_ccc hccc

/-- Every hereditarily paracompact normal `T₁` space satisfying the countable chain condition is
perfectly normal: every open subspace inherits both ccc and paracompactness, hence is Lindelöf,
making the space regular and hereditarily Lindelöf. -/
theorem hereditarilyParacompact_ccc_normal_t1_perfectlyNormal {X : Type u} [TopologicalSpace X]
    [HereditarilyParacompactSpace X] [NormalSpace X] [T1Space X]
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable) :
    PerfectlyNormalSpace X := by
  have : HereditarilyLindelofSpace X := .of_forall_isOpen fun U hUo ↦ by
    have : ParacompactSpace U := HereditarilyParacompactSpace.out U
    have hUccc : ∀ S : Set (Set U), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
        S.Countable := fun S hSo hSd ↦ by
      let emb : Set U → Set X := fun s ↦ Subtype.val '' s
      have hemb_inj : Injective emb := Subtype.val_injective.image_injective
      have himg : (emb '' S).Countable := hccc (emb '' S)
        (by
          rintro _ ⟨s, hs, rfl⟩
          exact ⟨hUo.isOpenMap_subtype_val s (hSo s hs).1, (hSo s hs).2.image _⟩)
        (by
          rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ hne
          exact (hSd hs₁ hs₂ fun h ↦ hne (congrArg emb h)).image
            Subtype.val_injective.injOn (subset_univ _) (subset_univ _))
      exact MapsTo.countable_of_injOn (mapsTo_image emb S) hemb_inj.injOn himg
    have : LindelofSpace U := paracompact_ccc_lindelof hUccc
    exact isLindelof_iff_lindelofSpace.2 inferInstance
  exact TopologyByExample.perfectlyNormalSpace_of_regularSpace_of_hereditarilyLindelofSpace

/-! ### Order-topology helpers for compact linearly ordered spaces -/

/-- The canonical homeomorphism between a topological space and its order dual. -/
private def toDualHomeomorph (X : Type u) [TopologicalSpace X] : X ≃ₜ Xᵒᵈ where
  toFun := OrderDual.toDual
  invFun := OrderDual.ofDual
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

/-- In a compact linearly ordered topological space, every nonempty subset has a least upper
bound. -/
private theorem exists_isLUB_of_compact_orderTopology {X : Type u} [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X] [CompactSpace X] {A : Set X} (hA : A.Nonempty) :
    ∃ s : X, IsLUB A s := by
  obtain ⟨a₀, _⟩ := hA
  obtain ⟨top, -, htop⟩ := isCompact_univ.exists_isGreatest ⟨a₀, mem_univ a₀⟩
  have hUclosed : IsClosed (upperBounds A) := by
    have hEq : upperBounds A = ⋂ a ∈ A, Ici a := by
      ext x
      simp [upperBounds]
    rw [hEq]
    exact isClosed_biInter fun _ _ ↦ isClosed_Ici
  have hUne : (upperBounds A).Nonempty := ⟨top, fun a _ ↦ htop (mem_univ a)⟩
  obtain ⟨s, hsU, hsmin⟩ := hUclosed.isCompact.exists_isLeast hUne
  exact ⟨s, hsU, hsmin⟩

/-- In a linearly ordered topological space, the least upper bound of a nonempty set lies in its
closure. -/
private theorem mem_closure_of_isLUB {X : Type u} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] {A : Set X} {s : X} (hA : A.Nonempty) (hs : IsLUB A s) :
    s ∈ closure A := by
  rw [mem_closure_iff_nhds]
  intro W hW
  rcases orderTopology_nhds_cases hW with
      huniv | ⟨a, has, haW⟩ | ⟨b, hsb, hbW⟩ | ⟨a, b, has, hsb, habW⟩
  · obtain ⟨x, hxA⟩ := hA
    exact ⟨x, huniv x, hxA⟩
  · have hnot : a ∉ upperBounds A := fun ha ↦ not_lt_of_ge (hs.2 ha) has
    simp only [upperBounds, mem_ofPred_eq, not_forall, not_le] at hnot
    obtain ⟨x, hxA, hax⟩ := hnot
    exact ⟨x, haW hax, hxA⟩
  · obtain ⟨x, hxA⟩ := hA
    exact ⟨x, hbW (lt_of_le_of_lt (hs.1 hxA) hsb), hxA⟩
  · have hnot : a ∉ upperBounds A := fun ha ↦ not_lt_of_ge (hs.2 ha) has
    simp only [upperBounds, mem_ofPred_eq, not_forall, not_le] at hnot
    obtain ⟨x, hxA, hax⟩ := hnot
    exact ⟨x, habW ⟨hax, lt_of_le_of_lt (hs.1 hxA) hsb⟩, hxA⟩

/-! ### Compact first-countable LOTS are hereditarily paracompact -/

/-- Locally finite refinement of the upper half `{y ∈ C | c₀ ≤ y}` of a finite-interval-covered
open class `C` in a subspace `Y` of a compact first-countable LOTS `X`. -/
private theorem locallyFinite_refinement_upper_of_compact_orderTopology {X : Type u} [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X] [CompactSpace X] [FirstCountableTopology X]
    {Y : Set X} {U : Set (Set Y)} (hUo : ∀ u ∈ U, IsOpen u) {C : Set Y} (hCo : IsOpen C)
    (hCfin : ∀ a ∈ C, ∀ b ∈ C,
      ∃ F : Finset (Set Y), (F : Set (Set Y)) ⊆ U ∧ Icc a b ⊆ ⋃ u ∈ F, u)
    {c₀ : Y} (hc₀ : c₀ ∈ C) :
    ∃ V : Set (Set Y), (∀ v ∈ V, IsOpen v ∧ v ⊆ C ∧ ∃ u ∈ U, v ⊆ u) ∧
      {y ∈ C | c₀ ≤ y} ⊆ ⋃₀ V ∧
      ∀ y ∈ C, ∃ t ∈ 𝓝 y, {v ∈ V | (v ∩ t).Nonempty}.Finite := by
  classical
  let Cpos : Set Y := {y ∈ C | c₀ ≤ y}
  by_cases hmax : ∃ m ∈ Cpos, ∀ y ∈ Cpos, y ≤ m
  · rcases hmax with ⟨m, hm, hmax⟩
    obtain ⟨F, hFU, hFcov⟩ := hCfin c₀ hc₀ m hm.1
    refine ⟨(fun u ↦ u ∩ C) '' (F : Set (Set Y)), ?_, ?_, ?_⟩
    · rintro _ ⟨u, huF, rfl⟩
      exact ⟨(hUo u (hFU huF)).inter hCo, inter_subset_right, u, hFU huF, inter_subset_left⟩
    · intro y hy
      obtain ⟨u, huF, hyu⟩ := mem_iUnion₂.1 (hFcov ⟨hy.2, hmax y hy⟩)
      exact mem_sUnion.2 ⟨u ∩ C, ⟨u, huF, rfl⟩, hyu, hy.1⟩
    · intro y _
      exact ⟨univ, univ_mem, (F.finite_toSet.image _).subset fun _ hv ↦ hv.1⟩
  · push Not at hmax
    let A : Set X := Subtype.val '' Cpos
    have hAne : A.Nonempty := ⟨c₀.val, c₀, ⟨hc₀, le_rfl⟩, rfl⟩
    obtain ⟨s, hs⟩ := exists_isLUB_of_compact_orderTopology hAne
    have hlt_s : ∀ y ∈ Cpos, y.val < s := by
      intro y hy
      refine lt_of_le_of_ne (hs.1 ⟨y, hy, rfl⟩) fun heq ↦ ?_
      obtain ⟨z, hz, hyz⟩ := hmax y hy
      have hzs : z.val ≤ s := hs.1 ⟨z, hz, rfl⟩
      exact not_lt_of_ge (show z.val ≤ y.val from heq.symm ▸ hzs) hyz
    obtain ⟨B, hB⟩ := Filter.exists_antitone_basis (𝓝 s)
    have hstep : ∀ (a : Cpos) (n : ℕ), ∃ z : Cpos, z.val.val ∈ B n ∧ a.val < z.val := by
      intro a n
      have hW : B n ∩ Ioi a.val.val ∈ 𝓝 s :=
        inter_mem (hB.mem n) (isOpen_Ioi.mem_nhds (hlt_s a.val a.property))
      obtain ⟨x, ⟨hxB, hxa⟩, ⟨z, hz, rfl⟩⟩ :=
        mem_closure_iff_nhds.1 (mem_closure_of_isLUB hAne hs) _ hW
      exact ⟨⟨z, hz⟩, hxB, hxa⟩
    let cSub : ℕ → Cpos := Nat.rec ⟨c₀, hc₀, le_rfl⟩ fun n prev ↦ Classical.choose (hstep prev n)
    let c : ℕ → Y := fun n ↦ (cSub n).val
    have hc0 : c 0 = c₀ := rfl
    have hcCpos : ∀ n, c n ∈ Cpos := fun n ↦ (cSub n).property
    have hc_lt : ∀ n, c n < c (n + 1) := fun n ↦ (Classical.choose_spec (hstep (cSub n) n)).2
    have hc_mono : StrictMono c := strictMono_nat_of_lt_succ hc_lt
    have hc_memB : ∀ n, (c (n + 1)).val ∈ B n :=
      fun n ↦ (Classical.choose_spec (hstep (cSub n) n)).1
    have hc_cof : ∀ y ∈ Cpos, ∃ n, y < c n := by
      intro y hy
      obtain ⟨n, hn⟩ := hB.mem_iff.1 (isOpen_Ioi.mem_nhds (hlt_s y hy))
      exact ⟨n + 1, hn (hc_memB n)⟩
    have hc_cof_all : ∀ y ∈ C, ∃ n, y < c n := by
      intro y hy
      rcases le_or_gt c₀ y with hle | hlt
      · exact hc_cof y ⟨hy, hle⟩
      · exact ⟨0, hc0.symm ▸ hlt⟩
    choose F hFU hFcov using fun n ↦ hCfin (c n) (hcCpos n).1 (c (n + 1)) (hcCpos (n + 1)).1
    let W : ℕ → Set Y := fun n ↦ match n with
      | 0 => C ∩ Subtype.val ⁻¹' Iio (c 2).val
      | k + 1 => C ∩ Subtype.val ⁻¹' Ioo (c k).val (c (k + 3)).val
    have hWo : ∀ n, IsOpen (W n) := by
      rintro (_ | k)
      · exact hCo.inter (isOpen_Iio.preimage continuous_subtype_val)
      · exact hCo.inter (isOpen_Ioo.preimage continuous_subtype_val)
    have hWC : ∀ n, W n ⊆ C := by
      rintro (_ | k) <;> exact inter_subset_left
    let V : Set (Set Y) := ⋃ n : ℕ, (fun u ↦ u ∩ W n) '' (F n : Set (Set Y))
    refine ⟨V, ?_, ?_, ?_⟩
    · intro v hv
      rcases mem_iUnion.1 hv with ⟨n, u, huF, rfl⟩
      exact ⟨(hUo u (hFU n huF)).inter (hWo n), inter_subset_right.trans (hWC n),
        u, hFU n huF, inter_subset_left⟩
    · intro y hy
      have hex : ∃ m, y < c m := hc_cof y hy
      let m := Nat.find hex
      have hm_lt : y < c m := Nat.find_spec hex
      have hm_ne : m ≠ 0 := fun h0 ↦
        not_lt_of_ge (show c m ≤ y by rw [h0, hc0]; exact hy.2) hm_lt
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
      rw [hn] at hm_lt
      have hcn_le : c n ≤ y :=
        le_of_not_gt (Nat.find_min hex (show n < m by rw [hn]; exact Nat.lt_succ_self n))
      obtain ⟨u, huF, hyu⟩ := mem_iUnion₂.1 (hFcov n ⟨hcn_le, hm_lt.le⟩)
      have hyW : y ∈ W n := by
        cases n with
        | zero => exact ⟨hy.1, lt_trans hm_lt (hc_lt 1)⟩
        | succ k =>
          exact ⟨hy.1, lt_of_lt_of_le (hc_lt k) hcn_le, lt_trans hm_lt (hc_lt (k + 2))⟩
      exact mem_sUnion.2 ⟨u ∩ W n, mem_iUnion.2 ⟨n, u, huF, rfl⟩, hyu, hyW⟩
    · intro y hy
      obtain ⟨m, hm⟩ := hc_cof_all y hy
      let t : Set Y := Subtype.val ⁻¹' Iio (c m).val
      refine ⟨t, (isOpen_Iio.preimage continuous_subtype_val).mem_nhds hm, ?_⟩
      let S : Set (Set Y) :=
        ⋃ n ∈ Finset.range (m + 1), (fun u ↦ u ∩ W n) '' (F n : Set (Set Y))
      have hSfin : S.Finite :=
        (Finset.range (m + 1)).finite_toSet.biUnion fun n _ ↦ (F n).finite_toSet.image _
      refine hSfin.subset fun v ⟨hvV, z, hzv, hzt⟩ ↦ ?_
      rcases mem_iUnion.1 hvV with ⟨n, u, huF, rfl⟩
      have hn : n < m + 1 := by
        by_contra hge
        have hle : m + 1 ≤ n := le_of_not_gt hge
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hmk : m ≤ k := by omega
        have hcz : (c k).val < z.val := hzv.2.2.1
        have hzm : z.val < (c m).val := hzt
        exact not_lt_of_ge (hc_mono.monotone hmk) (lt_trans hcz hzm)
      exact mem_iUnion₂.2 ⟨n, Finset.mem_range.2 hn, u, huF, rfl⟩

/-- Locally finite refinement of a single finite-interval-covered open class `C` in a subspace `Y`
of a compact first-countable LOTS `X`, combining the upper and lower halves via `OrderDual`. -/
private theorem locallyFinite_refinement_class_of_compact_orderTopology {X : Type u} [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X] [CompactSpace X] [FirstCountableTopology X]
    {Y : Set X} {U : Set (Set Y)} (hUo : ∀ u ∈ U, IsOpen u) {C : Set Y} (hCo : IsOpen C)
    (hCfin : ∀ a ∈ C, ∀ b ∈ C,
      ∃ F : Finset (Set Y), (F : Set (Set Y)) ⊆ U ∧ Icc a b ⊆ ⋃ u ∈ F, u)
    {c₀ : Y} (hc₀ : c₀ ∈ C) :
    ∃ V : Set (Set Y), (∀ v ∈ V, IsOpen v ∧ v ⊆ C ∧ ∃ u ∈ U, v ⊆ u) ∧
      C ⊆ ⋃₀ V ∧
      ∀ y ∈ C, ∃ t ∈ 𝓝 y, {v ∈ V | (v ∩ t).Nonempty}.Finite := by
  classical
  obtain ⟨Vpos, hVpos_prop, hVpos_cov, hVpos_lf⟩ :=
    locallyFinite_refinement_upper_of_compact_orderTopology hUo hCo hCfin hc₀
  let eX := toDualHomeomorph X
  have : CompactSpace Xᵒᵈ := eX.compactSpace
  have : FirstCountableTopology Xᵒᵈ :=
    ⟨fun x ↦ FirstCountableTopology.nhds_generated_countable (OrderDual.ofDual x)⟩
  let Yd : Set Xᵒᵈ := OrderDual.ofDual ⁻¹' Y
  let eY : Y ≃ₜ Yd :=
    { toFun := fun y ↦ ⟨OrderDual.toDual y.val, y.property⟩
      invFun := fun y ↦ ⟨OrderDual.ofDual y.val, y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val.subtype_mk fun y ↦ y.property
      continuous_invFun := continuous_subtype_val.subtype_mk fun y ↦ y.property }
  let Ud : Set (Set Yd) := (fun u ↦ eY '' u) '' U
  have hUdo : ∀ u ∈ Ud, IsOpen u := by
    rintro _ ⟨u, hu, rfl⟩
    exact eY.isOpenMap u (hUo u hu)
  let Cd : Set Yd := eY '' C
  have hCdo : IsOpen Cd := eY.isOpenMap C hCo
  have hCdfin : ∀ a ∈ Cd, ∀ b ∈ Cd,
      ∃ F : Finset (Set Yd), (F : Set (Set Yd)) ⊆ Ud ∧ Icc a b ⊆ ⋃ u ∈ F, u := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨F, hFU, hFcov⟩ := hCfin b hb a ha
    refine ⟨F.image (fun u ↦ eY '' u), ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_image.1 hu with ⟨u', hu', rfl⟩
      exact ⟨u', hFU hu', rfl⟩
    · intro z ⟨haz, hzb⟩
      have hzI : eY.symm z ∈ Icc b a := ⟨hzb, haz⟩
      obtain ⟨u, huF, hzu⟩ := mem_iUnion₂.1 (hFcov hzI)
      exact mem_iUnion₂.2 ⟨eY '' u, Finset.mem_image.2 ⟨u, huF, rfl⟩,
        ⟨eY.symm z, hzu, eY.apply_symm_apply z⟩⟩
  obtain ⟨Vd, hVd_prop, hVd_cov, hVd_lf⟩ :=
    locallyFinite_refinement_upper_of_compact_orderTopology hUdo hCdo hCdfin
      (mem_image_of_mem eY hc₀)
  let Vneg : Set (Set Y) := (fun v ↦ eY ⁻¹' v) '' Vd
  have hVneg_prop : ∀ v ∈ Vneg, IsOpen v ∧ v ⊆ C ∧ ∃ u ∈ U, v ⊆ u := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hvo, hvC, _, ⟨u, huU, rfl⟩, hvu⟩ := hVd_prop v hv
    refine ⟨hvo.preimage eY.continuous, fun y hy ↦ ?_, u, huU, fun y hy ↦ ?_⟩
    · obtain ⟨y', hy'C, hEq⟩ := hvC hy
      exact eY.injective hEq ▸ hy'C
    · obtain ⟨y', hy'u, hEq⟩ := hvu hy
      exact eY.injective hEq ▸ hy'u
  have hVneg_cov : {y ∈ C | y ≤ c₀} ⊆ ⋃₀ Vneg := by
    intro y ⟨hyC, hyc₀⟩
    have hy' : eY y ∈ {z ∈ Cd | eY c₀ ≤ z} := ⟨mem_image_of_mem eY hyC, hyc₀⟩
    obtain ⟨v, hvVd, hyv⟩ := mem_sUnion.1 (hVd_cov hy')
    exact mem_sUnion.2 ⟨eY ⁻¹' v, ⟨v, hvVd, rfl⟩, hyv⟩
  have hVneg_lf : ∀ y ∈ C, ∃ t ∈ 𝓝 y, {v ∈ Vneg | (v ∩ t).Nonempty}.Finite := by
    intro y hyC
    obtain ⟨td, htd, hfin⟩ := hVd_lf (eY y) (mem_image_of_mem eY hyC)
    refine ⟨eY ⁻¹' td, eY.continuous.continuousAt htd, ?_⟩
    refine (hfin.image (fun v ↦ eY ⁻¹' v)).subset ?_
    rintro _ ⟨⟨v, hvVd, rfl⟩, z, hzv, hzt⟩
    exact ⟨v, ⟨hvVd, eY z, hzv, hzt⟩, rfl⟩
  refine ⟨Vpos ∪ Vneg, ?_, ?_, ?_⟩
  · rintro v (hv | hv)
    · exact hVpos_prop v hv
    · exact hVneg_prop v hv
  · intro y hyC
    rcases le_or_gt c₀ y with hle | hlt
    · exact sUnion_mono subset_union_left (hVpos_cov ⟨hyC, hle⟩)
    · exact sUnion_mono subset_union_right (hVneg_cov ⟨hyC, hlt.le⟩)
  · intro y hyC
    obtain ⟨t₁, ht₁, hfin₁⟩ := hVpos_lf y hyC
    obtain ⟨t₂, ht₂, hfin₂⟩ := hVneg_lf y hyC
    refine ⟨t₁ ∩ t₂, inter_mem ht₁ ht₂,
      (hfin₁.union hfin₂).subset fun v ⟨hv, z, hzv, hzt₁, hzt₂⟩ ↦ ?_⟩
    rcases hv with hv | hv
    · exact Or.inl ⟨hv, z, hzv, hzt₁⟩
    · exact Or.inr ⟨hv, z, hzv, hzt₂⟩

/-- Every compact first-countable linearly orderable space is hereditarily paracompact. -/
theorem compact_linearlyOrderable_firstCountable_hereditarilyParacompact
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [FirstCountableTopology X]
    (hlo : ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder) :
    HereditarilyParacompactSpace X := ⟨fun Y ↦ by
  classical
  rcases hlo with ⟨o, ho⟩
  let := o
  refine paracompactSpace_iff_sets.2 fun U hUo hU ↦ ?_
  let Rel : Y → Y → Prop := fun y z ↦
    ∃ F : Finset (Set Y), (F : Set (Set Y)) ⊆ U ∧ Icc (min y z) (max y z) ⊆ ⋃ u ∈ F, u
  have hRel_refl : ∀ y : Y, Rel y y := fun y ↦ by
    obtain ⟨u, huU, hyu⟩ := mem_sUnion.1 (hU.symm ▸ mem_univ y)
    refine ⟨{u}, by simpa using huU, fun w ⟨hw1, hw2⟩ ↦ ?_⟩
    have hwy : w = y := le_antisymm (by simpa using hw2) (by simpa using hw1)
    exact mem_iUnion₂.2 ⟨u, Finset.mem_singleton_self u, hwy ▸ hyu⟩
  have hRel_symm : ∀ {y z : Y}, Rel y z → Rel z y := by
    rintro y z ⟨F, hFU, hFcov⟩
    exact ⟨F, hFU, by rwa [min_comm z y, max_comm z y]⟩
  have hRel_trans : ∀ {x y z : Y}, Rel x y → Rel y z → Rel x z := by
    rintro x y z ⟨F₁, hF₁U, hF₁cov⟩ ⟨F₂, hF₂U, hF₂cov⟩
    refine ⟨F₁ ∪ F₂, by rw [Finset.coe_union]; exact union_subset hF₁U hF₂U, fun w ⟨hw1, hw2⟩ ↦ ?_⟩
    rcases le_total w y with hwy | hyw
    · rcases min_le_iff.1 hw1 with hxw | hzw
      · obtain ⟨u, hu, hwu⟩ := mem_iUnion₂.1 (hF₁cov ⟨le_trans (min_le_left x y) hxw,
          le_trans hwy (le_max_right x y)⟩)
        exact mem_iUnion₂.2 ⟨u, Finset.mem_union_left F₂ hu, hwu⟩
      · obtain ⟨u, hu, hwu⟩ := mem_iUnion₂.1 (hF₂cov ⟨le_trans (min_le_right y z) hzw,
          le_trans hwy (le_max_left y z)⟩)
        exact mem_iUnion₂.2 ⟨u, Finset.mem_union_right F₁ hu, hwu⟩
    · rcases le_max_iff.1 hw2 with hwx | hwz
      · obtain ⟨u, hu, hwu⟩ := mem_iUnion₂.1 (hF₁cov ⟨le_trans (min_le_right x y) hyw,
          le_trans hwx (le_max_left x y)⟩)
        exact mem_iUnion₂.2 ⟨u, Finset.mem_union_left F₂ hu, hwu⟩
      · obtain ⟨u, hu, hwu⟩ := mem_iUnion₂.1 (hF₂cov ⟨le_trans (min_le_left y z) hyw,
          le_trans hwz (le_max_right y z)⟩)
        exact mem_iUnion₂.2 ⟨u, Finset.mem_union_right F₁ hu, hwu⟩
  let cls : Y → Set Y := fun y ↦ {z : Y | Rel y z}
  have hcls_open : ∀ y : Y, IsOpen (cls y) := fun y ↦ by
    rw [isOpen_iff_mem_nhds]
    intro z hzy
    obtain ⟨u, huU, hzu⟩ := mem_sUnion.1 (hU.symm ▸ mem_univ z)
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.1 (hUo u huU)
    have hsub : ∀ {I : Set X}, IsOpen I → z.val ∈ I → I ⊆ W →
        (∀ a ∈ I, ∀ b ∈ I, Icc a b ⊆ I) → cls y ∈ 𝓝 z := fun hIo hzI hIW hconv ↦ by
      refine Filter.mem_of_superset ((hIo.preimage continuous_subtype_val).mem_nhds hzI) ?_
      intro w hwI
      refine hRel_trans hzy ⟨{Subtype.val ⁻¹' W}, by simpa using huU, fun t ⟨ht1, ht2⟩ ↦ ?_⟩
      refine mem_iUnion₂.2 ⟨Subtype.val ⁻¹' W, Finset.mem_singleton_self _, hIW ?_⟩
      rcases le_total z w with hzw | hwz
      · rw [min_eq_left hzw] at ht1
        rw [max_eq_right hzw] at ht2
        exact hconv z.val hzI w.val hwI ⟨ht1, ht2⟩
      · rw [min_eq_right hwz] at ht1
        rw [max_eq_left hwz] at ht2
        exact hconv w.val hwI z.val hzI ⟨ht1, ht2⟩
    rcases orderTopology_nhds_cases (hWo.mem_nhds hzu) with
        huniv | ⟨a, haz, haW⟩ | ⟨b, hzb, hbW⟩ | ⟨a, b, haz, hzb, habW⟩
    · exact hsub isOpen_univ (mem_univ _) (fun x _ ↦ huniv x) (fun _ _ _ _ _ _ ↦ trivial)
    · exact hsub isOpen_Ioi haz haW (fun p hp _ _ t ⟨hpt, _⟩ ↦ lt_of_lt_of_le hp hpt)
    · exact hsub isOpen_Iio hzb hbW (fun _ _ q hq t ⟨_, htq⟩ ↦ lt_of_le_of_lt htq hq)
    · exact hsub isOpen_Ioo ⟨haz, hzb⟩ habW
        (fun p hp q hq t ⟨hpt, htq⟩ ↦ ⟨lt_of_lt_of_le hp.1 hpt, lt_of_le_of_lt htq hq.2⟩)
  let Classes : Set (Set Y) := range cls
  have hCref : ∀ C : Classes, ∃ V : Set (Set Y),
      (∀ v ∈ V, IsOpen v ∧ v ⊆ C.val ∧ ∃ u ∈ U, v ⊆ u) ∧
      C.val ⊆ ⋃₀ V ∧
      ∀ y ∈ C.val, ∃ t ∈ 𝓝 y, {v ∈ V | (v ∩ t).Nonempty}.Finite := by
    rintro ⟨C, c₀, rfl⟩
    refine locallyFinite_refinement_class_of_compact_orderTopology hUo (hcls_open c₀) ?_
      (hRel_refl c₀)
    intro a ha b hb
    obtain ⟨F, hFU, hFcov⟩ := hRel_trans (hRel_symm ha) hb
    refine ⟨F, hFU, fun w ⟨haw, hwb⟩ ↦ hFcov ⟨le_trans (min_le_left a b) haw,
      le_trans hwb (le_max_right a b)⟩⟩
  choose Vc hVc_prop hVc_cov hVc_lf using hCref
  let V : Set (Set Y) := ⋃ C : Classes, Vc C
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases mem_iUnion.1 hv with ⟨C, hvC⟩
    exact (hVc_prop C v hvC).1
  · refine eq_univ_of_forall fun y ↦ ?_
    let Cy : Classes := ⟨cls y, y, rfl⟩
    obtain ⟨v, hv, hyv⟩ := mem_sUnion.1 (hVc_cov Cy (hRel_refl y))
    exact mem_sUnion.2 ⟨v, mem_iUnion.2 ⟨Cy, hv⟩, hyv⟩
  · rw [locallyFinite_subtype_iff]
    intro y
    let Cy : Classes := ⟨cls y, y, rfl⟩
    obtain ⟨t, ht, hfin⟩ := hVc_lf Cy y (hRel_refl y)
    refine ⟨t ∩ cls y, inter_mem ht ((hcls_open y).mem_nhds (hRel_refl y)), hfin.subset ?_⟩
    rintro v ⟨hvV, z, hzv, hzt, hzy⟩
    rcases mem_iUnion.1 hvV with ⟨C, hvC⟩
    have hCEq : C = Cy := by
      apply Subtype.ext
      rcases C.property with ⟨c, hc⟩
      have hzC : z ∈ C.val := (hVc_prop C v hvC).2.1 hzv
      rw [← hc] at hzC ⊢
      ext w
      exact ⟨fun hcw ↦ hRel_trans hzy (hRel_trans (hRel_symm hzC) hcw),
        fun hyw ↦ hRel_trans hzC (hRel_trans (hRel_symm hzy) hyw)⟩
    exact ⟨hCEq ▸ hvC, z, hzv, hzt⟩
  · intro v hv
    rcases mem_iUnion.1 hv with ⟨C, hvC⟩
    exact (hVc_prop C v hvC).2.2⟩

/-! ### Compact hereditarily paracompact LOTS are first countable -/

/-- In a compact hereditarily paracompact linearly ordered topological space, every nonempty open
initial ray `Iio x` admits a countable cofinal subset. -/
private theorem exists_countable_cofinal_Iio_of_compact_hereditarilyParacompact {X : Type u}
    [LinearOrder X] [TopologicalSpace X] [OrderTopology X] [CompactSpace X]
    [HereditarilyParacompactSpace X] {x : X} (hne : (Iio x).Nonempty) :
    ∃ L ⊆ Iio x, L.Countable ∧ ∀ y < x, ∃ l ∈ L, y ≤ l := by
  by_contra hno
  push Not at hno
  let Z : Set X := Iio x
  have hZomega : ∀ C : Set Z, C.Countable → IsCompact (closure C) := fun C hCc ↦ by
    let A : Set X := Subtype.val '' C
    obtain ⟨b, hbx, hb⟩ := hno A (Subtype.coe_image_subset Z C) (hCc.image _)
    have hcl_sub : closure A ⊆ Iic b := closure_minimal (fun a ha ↦ (hb a ha).le) isClosed_Iic
    have hcl_Z : closure A ⊆ Z := hcl_sub.trans fun z hz ↦ lt_of_le_of_lt hz hbx
    have hcl_eq : closure C = Subtype.val ⁻¹' closure A :=
      Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image C
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, hcl_eq,
      image_preimage_eq_iff.2 (by rwa [Subtype.range_coe])]
    exact isClosed_closure.isCompact
  have : CountablyCompactSpace Z := countablyCompactSpace_of_omegaBounded hZomega
  have : ParacompactSpace Z := HereditarilyParacompactSpace.out Z
  have : CompactSpace Z := compactSpace_of_paracompactSpace_of_countablyCompactSpace
  have hZcomp : IsCompact Z := isCompact_iff_compactSpace.2 inferInstance
  obtain ⟨m, hmZ, hmmax⟩ := hZcomp.exists_isGreatest hne
  obtain ⟨y, hyx, hmy⟩ := hno {m} (singleton_subset_iff.2 hmZ) (countable_singleton m)
  exact not_lt_of_ge (hmmax hyx) (hmy m rfl)

/-- Every compact hereditarily paracompact linearly orderable space is first countable. -/
theorem compact_linearlyOrderable_hereditarilyParacompact_firstCountable
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [HereditarilyParacompactSpace X]
    (hlo : ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder) :
    FirstCountableTopology X := ⟨fun x ↦ by
  classical
  rcases hlo with ⟨o, ho⟩
  let := o
  have hL : ∃ L ⊆ Iio x, L.Countable ∧ ∀ y < x, ∃ l ∈ L, y ≤ l := by
    by_cases hne : (Iio x).Nonempty
    · exact exists_countable_cofinal_Iio_of_compact_hereditarilyParacompact hne
    · refine ⟨∅, empty_subset _, countable_empty, fun y hy ↦ ?_⟩
      exact False.elim (hne ⟨y, hy⟩)
  have hR : ∃ R ⊆ Ioi x, R.Countable ∧ ∀ y, x < y → ∃ r ∈ R, r ≤ y := by
    by_cases hne : (Ioi x).Nonempty
    · let eX := toDualHomeomorph X
      have : CompactSpace Xᵒᵈ := eX.compactSpace
      have : HereditarilyParacompactSpace Xᵒᵈ :=
        (Homeomorph.hereditarilyParacompactSpace_iff eX).1 inferInstance
      have hne' : (Iio (OrderDual.toDual x)).Nonempty := by
        obtain ⟨y, hy⟩ := hne
        exact ⟨OrderDual.toDual y, hy⟩
      obtain ⟨Ld, hLdsub, hLdc, hLdcof⟩ :=
        exists_countable_cofinal_Iio_of_compact_hereditarilyParacompact hne'
      refine ⟨OrderDual.ofDual '' Ld, ?_, hLdc.image _, fun y hxy ↦ ?_⟩
      · rintro _ ⟨l, hl, rfl⟩
        exact hLdsub hl
      · obtain ⟨l, hl, hly⟩ := hLdcof (OrderDual.toDual y) hxy
        exact ⟨OrderDual.ofDual l, mem_image_of_mem _ hl, hly⟩
    · refine ⟨∅, empty_subset _, countable_empty, fun y hy ↦ ?_⟩
      exact False.elim (hne ⟨y, hy⟩)
  obtain ⟨L, hLsub, hLc, hLcof⟩ := hL
  obtain ⟨R, hRsub, hRc, hRcof⟩ := hR
  let B : Set (Set X) :=
    {univ} ∪ (Ioi '' L) ∪ (Iio '' R) ∪ ((fun p : X × X ↦ Ioo p.1 p.2) '' (L ×ˢ R))
  have hBc : B.Countable :=
    (((countable_singleton univ).union (hLc.image _)).union (hRc.image _)).union
      ((hLc.prod hRc).image _)
  have hBmem : ∀ s ∈ B, s ∈ 𝓝 x := by
    rintro s (((rfl | ⟨l, hl, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨⟨l, r⟩, ⟨hl, hr⟩, rfl⟩)
    · exact univ_mem
    · exact isOpen_Ioi.mem_nhds (hLsub hl)
    · exact isOpen_Iio.mem_nhds (hRsub hr)
    · exact isOpen_Ioo.mem_nhds ⟨hLsub hl, hRsub hr⟩
  have hBbasis : (𝓝 x).HasBasis (· ∈ B) id := by
    refine ⟨fun V ↦ ⟨fun hV ↦ ?_, fun ⟨s, hsB, hsV⟩ ↦ mem_of_superset (hBmem s hsB) hsV⟩⟩
    rcases orderTopology_nhds_cases hV with
        huniv | ⟨a, hax, haV⟩ | ⟨b, hxb, hbV⟩ | ⟨a, b, hax, hxb, habV⟩
    · exact ⟨univ, Or.inl (Or.inl (Or.inl rfl)), fun y _ ↦ huniv y⟩
    · obtain ⟨l, hlL, hal⟩ := hLcof a hax
      exact ⟨Ioi l, Or.inl (Or.inl (Or.inr ⟨l, hlL, rfl⟩)),
        fun y hy ↦ haV (lt_of_le_of_lt hal hy)⟩
    · obtain ⟨r, hrR, hrb⟩ := hRcof b hxb
      exact ⟨Iio r, Or.inl (Or.inr ⟨r, hrR, rfl⟩), fun y hy ↦ hbV (lt_of_lt_of_le hy hrb)⟩
    · obtain ⟨l, hlL, hal⟩ := hLcof a hax
      obtain ⟨r, hrR, hrb⟩ := hRcof b hxb
      exact ⟨Ioo l r, Or.inr ⟨(l, r), ⟨hlL, hrR⟩, rfl⟩,
        fun y ⟨hly, hyr⟩ ↦ habV ⟨lt_of_le_of_lt hal hly, lt_of_lt_of_le hyr hrb⟩⟩
  have hcb : (𝓝 x).HasCountableBasis (· ∈ B) id := ⟨hBbasis, hBc⟩
  exact hcb.isCountablyGenerated⟩

end TopologyByExample.CompactHausdorff
