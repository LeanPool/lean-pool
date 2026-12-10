/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Instances.Nat
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Theorems.DispersionPoint
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.SierpinskiContinuum

/-!
# Compact T₁ dispersion-free biconnected spaces from a free ultrafilter

This file builds two ZFC compact, T₁, non-Hausdorff, strongly connected, dispersion-free
biconnected spaces using `Filter.hyperfilter ℕ`:

1. `TopologyByExample.CompactUltrafilterTopology`: `Option ℕ`, where a nonempty open set meets
   `ℕ` in a member of `hyperfilter ℕ` and omits only finitely many elements of `ℕ` if it contains
   `none`. It is compact, T₁, non-Hausdorff, hyperconnected (hence locally connected and strongly
   connected), countable (hence totally path disconnected), biconnected, and dispersion-free.
2. `TopologyByExample.CompactUltrafilterDoubledCantor`: `(ℕ ∪ {∞}) ⊔ C ⊔ C` where `C = ℕ → Bool`
   is the Cantor set. Both `range base` (open) and `range dup` carry the Cantor topology, while
   basic neighbourhoods of `dup c` combine `dup '' W`, `base '' (W \ {c})`, and a member of
   `hyperfilter ℕ`. It is compact, T₁, non-Hausdorff, strongly connected, biconnected,
   dispersion-free, and not locally connected.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

/-! ### 1. `CompactUltrafilterTopology` -/

/-- `Option ℕ` equipped with the compact free-ultrafilter topology: a nonempty set is open iff its
trace on `ℕ` lies in `hyperfilter ℕ` and (if `none` belongs to it) is cofinite in `ℕ`. -/
structure CompactUltrafilterTopology : Type where
  /-- The underlying point of `Option ℕ`. -/
  toOption : Option ℕ

namespace CompactUltrafilterTopology

/-- The compactifying point `∞`. -/
def infty : CompactUltrafilterTopology := ⟨none⟩

/-- A natural number point. -/
def nat (n : ℕ) : CompactUltrafilterTopology := ⟨some n⟩

theorem nat_injective : Function.Injective nat := fun _ _ h ↦
  Option.some_injective _ (congrArg toOption h)

theorem nat_ne_infty (n : ℕ) : nat n ≠ infty := fun h ↦
  Option.some_ne_none n (congrArg toOption h)

/-- Topology on `CompactUltrafilterTopology`. -/
instance instTopologicalSpace : TopologicalSpace CompactUltrafilterTopology where
  IsOpen U :=
    U = ∅ ∨ ({n : ℕ | nat n ∈ U} ∈ (hyperfilter ℕ : Filter ℕ) ∧
      (infty ∈ U → {n : ℕ | nat n ∉ U}.Finite))
  isOpen_univ := Or.inr ⟨Filter.univ_mem, fun _ ↦ by simp⟩
  isOpen_inter U₁ U₂ h₁ h₂ := by
    by_cases hemp : U₁ ∩ U₂ = ∅
    · exact Or.inl hemp
    · rcases h₁ with rfl | ⟨hu₁, hf₁⟩
      · simp at hemp
      · rcases h₂ with rfl | ⟨hu₂, hf₂⟩
        · simp at hemp
        · refine Or.inr ⟨Filter.inter_mem hu₁ hu₂, fun hinf ↦ ?_⟩
          have hsub : {n : ℕ | nat n ∉ U₁ ∩ U₂} ⊆
              {n : ℕ | nat n ∉ U₁} ∪ {n : ℕ | nat n ∉ U₂} := fun n hn ↦
            or_iff_not_imp_left.mpr fun h1 h2 ↦ hn ⟨not_not.mp h1, h2⟩
          exact ((hf₁ hinf.1).union (hf₂ hinf.2)).subset hsub
  isOpen_sUnion S hS := by
    by_cases hemp : ⋃₀ S = ∅
    · exact Or.inl hemp
    · obtain ⟨x, U, hUS, hxU⟩ := (nonempty_iff_ne_empty.symm).mp hemp
      rcases hS U hUS with rfl | ⟨huU, _⟩
      · exact hxU.elim
      · refine Or.inr ⟨Filter.mem_of_superset huU fun n hn ↦ ⟨U, hUS, hn⟩, fun hinf ↦ ?_⟩
        obtain ⟨V, hVS, hinfV⟩ := hinf
        rcases hS V hVS with rfl | ⟨_, hfV⟩
        · exact hinfV.elim
        · exact (hfV hinfV).subset fun n hn hnV ↦ hn ⟨V, hVS, hnV⟩

theorem isOpen_iff {U : Set CompactUltrafilterTopology} :
    IsOpen U ↔
      U = ∅ ∨ ({n : ℕ | nat n ∈ U} ∈ (hyperfilter ℕ : Filter ℕ) ∧
        (infty ∈ U → {n : ℕ | nat n ∉ U}.Finite)) :=
  Iff.rfl

instance : Nonempty CompactUltrafilterTopology := ⟨infty⟩

instance : Nontrivial CompactUltrafilterTopology := ⟨⟨nat 0, infty, nat_ne_infty 0⟩⟩

instance : Countable CompactUltrafilterTopology :=
  Function.Injective.countable (f := toOption) fun ⟨a⟩ ⟨b⟩ h ↦ by cases h; rfl

/-- `CompactUltrafilterTopology` is T₁. -/
instance t1Space : T1Space CompactUltrafilterTopology := by
  refine ⟨fun ⟨x⟩ ↦ isOpen_compl_iff.mp ?_⟩
  cases x with
  | none =>
    refine Or.inr ⟨Filter.mem_of_superset Filter.univ_mem fun n _ h ↦ nat_ne_infty n h,
      fun h ↦ (h rfl).elim⟩
  | some m =>
    have hcof : ({n : ℕ | nat n ∉ ({nat m}ᶜ : Set CompactUltrafilterTopology)}).Finite := by
      refine (finite_singleton m).subset fun n hn ↦ ?_
      simp only [mem_ofPred_eq, mem_compl_iff, mem_singleton_iff, not_not] at hn
      exact nat_injective hn
    have hmem : {n : ℕ | nat n ∈ ({nat m}ᶜ : Set CompactUltrafilterTopology)} ∈
        (hyperfilter ℕ : Filter ℕ) :=
      hyperfilter_le_cofinite (mem_cofinite.mpr hcof)
    exact Or.inr ⟨hmem, fun _ ↦ hcof⟩

/-- `CompactUltrafilterTopology` is compact. -/
instance compactSpace : CompactSpace CompactUltrafilterTopology := by
  rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
  intro ι U hUo hUcov
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hUcov (mem_univ infty))
  rcases hUo i₀ with hemp | ⟨_, hfin⟩
  · exact (hemp ▸ hi₀).elim
  · have hfin_pts : (nat '' {n : ℕ | nat n ∉ U i₀}).Finite := (hfin hi₀).image nat
    obtain ⟨s, hs⟩ := hfin_pts.isCompact.elim_finite_subcover U hUo fun x _ ↦ hUcov (mem_univ x)
    classical
    refine ⟨insert i₀ s, fun ⟨x⟩ _ ↦ ?_⟩
    cases x with
    | none => exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hi₀⟩
    | some n =>
      by_cases hn : nat n ∈ U i₀
      · exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hn⟩
      · obtain ⟨i, his, hni⟩ := mem_iUnion₂.mp (hs ⟨n, hn, rfl⟩)
        exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem his, hni⟩

/-- `CompactUltrafilterTopology` is hyperconnected. -/
instance preirreducibleSpace : PreirreducibleSpace CompactUltrafilterTopology := by
  refine ⟨fun U V hUo hVo hUne hVne ↦ ?_⟩
  rw [univ_inter] at hUne hVne ⊢
  rcases hUo with rfl | ⟨huU, _⟩
  · exact (hUne.ne_empty rfl).elim
  · rcases hVo with rfl | ⟨huV, _⟩
    · exact (hVne.ne_empty rfl).elim
    · obtain ⟨n, hnU, hnV⟩ := Filter.nonempty_of_mem (Filter.inter_mem huU huV)
      exact ⟨nat n, hnU, hnV⟩

/-- `CompactUltrafilterTopology` is not Hausdorff. -/
theorem not_t2Space : ¬T2Space CompactUltrafilterTopology := by
  intro _
  obtain ⟨U, V, hUo, hVo, h0, h1, hdisj⟩ := t2_separation (nat_ne_infty 0)
  obtain ⟨x, hxU, hxV⟩ :=
    PreirreducibleSpace.isPreirreducible_univ U V hUo hVo ⟨nat 0, mem_univ _, h0⟩
      ⟨infty, mem_univ _, h1⟩ |>.imp fun x hx ↦ hx.2
  exact Set.disjoint_left.mp hdisj hxU hxV

/-- `CompactUltrafilterTopology` is locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace CompactUltrafilterTopology :=
  locallyConnectedSpace_of_preirreducibleSpace

/-- `CompactUltrafilterTopology` is totally path disconnected, being countable and T₁. -/
theorem totallyPathDisconnectedSpace : TotallyPathDisconnectedSpace CompactUltrafilterTopology :=
  ⟨fun x _ h ↦ (mem_singleton_iff.mp (pathComponent_eq_singleton_of_countable x ▸ h)).symm⟩

/-- Every nondegenerate connected subset of `CompactUltrafilterTopology` meets `ℕ` in a member of
`hyperfilter ℕ`. -/
private theorem nat_trace_mem_hyperfilter {S : Set CompactUltrafilterTopology}
    (hS : IsPreconnected S) (hnt : ¬S.Subsingleton) :
    {n : ℕ | nat n ∈ S} ∈ (hyperfilter ℕ : Filter ℕ) := by
  by_contra hnot
  have hcompl : {n : ℕ | nat n ∉ S} ∈ (hyperfilter ℕ : Filter ℕ) :=
    (hyperfilter ℕ).mem_or_compl_mem {n : ℕ | nat n ∈ S} |>.resolve_left hnot
  have hno_nat : ∀ k : ℕ, nat k ∉ S := by
    intro k hkS
    let U : Set CompactUltrafilterTopology := nat '' ({n : ℕ | nat n ∉ S} ∪ {k})
    have hUo : IsOpen U := by
      refine Or.inr ⟨Filter.mem_of_superset hcompl fun n hn ↦ ⟨n, Or.inl hn, rfl⟩,
        fun ⟨n, _, hn⟩ ↦ (nat_ne_infty n hn).elim⟩
    have hUS : U ∩ S = {nat k} := by
      ext x
      simp only [U, mem_inter_iff, mem_image, mem_union, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨⟨n, hn | rfl, rfl⟩, hxS⟩
        · exact (hn hxS).elim
        · rfl
      · rintro rfl
        exact ⟨⟨k, Or.inr rfl, rfl⟩, hkS⟩
    have hclopen : IsOpen ((Subtype.val : S → CompactUltrafilterTopology) ⁻¹' {nat k}) ∧
        IsClosed ((Subtype.val : S → CompactUltrafilterTopology) ⁻¹' {nat k}) := by
      refine ⟨?_, isClosed_singleton.preimage continuous_subtype_val⟩
      have heq : (Subtype.val : S → CompactUltrafilterTopology) ⁻¹' {nat k} =
          (Subtype.val : S → CompactUltrafilterTopology) ⁻¹' U := by
        ext ⟨y, hy⟩
        simp only [mem_preimage, mem_singleton_iff]
        constructor
        · intro h; rw [h]; exact ⟨k, Or.inr rfl, rfl⟩
        · intro h; exact mem_singleton_iff.mp (hUS ▸ ⟨h, hy⟩)
      rw [heq]
      exact hUo.preimage continuous_subtype_val
    have hpcS : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
    rcases isClopen_iff.mp ⟨hclopen.2, hclopen.1⟩ with hemp | huniv
    · have : (⟨nat k, hkS⟩ : S) ∈ (∅ : Set S) := hemp ▸ rfl
      exact this
    · apply hnt
      intro a ha b hb
      have ha' : a = nat k := by
        have : (⟨a, ha⟩ : S) ∈ Subtype.val ⁻¹' ({nat k} : Set CompactUltrafilterTopology) := by
          rw [huniv]; trivial
        exact this
      have hb' : b = nat k := by
        have : (⟨b, hb⟩ : S) ∈ Subtype.val ⁻¹' ({nat k} : Set CompactUltrafilterTopology) := by
          rw [huniv]; trivial
        exact this
      exact ha'.trans hb'.symm
  apply hnt
  intro a ha b hb
  cases a with | mk oa =>
  cases b with | mk ob =>
  cases oa with
  | some m => exact (hno_nat m ha).elim
  | none =>
    cases ob with
    | some m => exact (hno_nat m hb).elim
    | none => rfl

/-- `CompactUltrafilterTopology` is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace CompactUltrafilterTopology := by
  have : PreconnectedSpace CompactUltrafilterTopology := inferInstance
  refine ⟨fun S T hS hT hdisj _ ↦ ?_⟩
  by_contra h
  push Not at h
  have hSm := nat_trace_mem_hyperfilter hS (not_subsingleton_iff.mpr h.1)
  have hTm := nat_trace_mem_hyperfilter hT (not_subsingleton_iff.mpr h.2)
  obtain ⟨n, hnS, hnT⟩ := Filter.nonempty_of_mem (Filter.inter_mem hSm hTm)
  exact Set.disjoint_left.mp hdisj hnS hnT

/-- `CompactUltrafilterTopology` has no dispersion point. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint CompactUltrafilterTopology := by
  intro ⟨p, hp⟩
  let A : Set CompactUltrafilterTopology := {x | x ≠ p ∧ x ≠ infty}
  have hAsub : A ⊆ {p}ᶜ := fun _ hx ↦ hx.1
  have hApc : IsPreconnected A := by
    intro U V hUo hVo _ ⟨x, hxA, hxU⟩ ⟨y, hyA, hyV⟩
    rcases hUo with rfl | ⟨huU, _⟩
    · exact hxU.elim
    · rcases hVo with rfl | ⟨huV, _⟩
      · exact hyV.elim
      · have hne_p : {n : ℕ | nat n ≠ p} ∈ (hyperfilter ℕ : Filter ℕ) := by
          cases p with | mk op =>
          cases op with
          | none =>
            exact Filter.mem_of_superset Filter.univ_mem fun n _ ↦ nat_ne_infty n
          | some m =>
            have hcof : ({n : ℕ | nat n ≠ ⟨some m⟩}ᶜ : Set ℕ).Finite := by
              refine (finite_singleton m).subset fun n hn ↦ ?_
              simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hn
              exact nat_injective hn
            exact hyperfilter_le_cofinite (mem_cofinite.mpr hcof)
        obtain ⟨n, ⟨hnU, hnV⟩, hnp⟩ :=
          Filter.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem huU huV) hne_p)
        exact ⟨nat n, ⟨hnp, nat_ne_infty n⟩, hnU, hnV⟩
  have hAnt : ¬A.Subsingleton := by
    intro hs
    have hinf : ({n : ℕ | nat n ≠ p}).Infinite := by
      cases p with | mk op =>
      cases op with
      | none => exact infinite_univ.mono fun n _ ↦ nat_ne_infty n
      | some m =>
        have : {n : ℕ | nat n ≠ ⟨some m⟩} = ({m}ᶜ : Set ℕ) := by
          ext n; simp [nat]
        rw [this]
        exact (finite_singleton m).infinite_compl
    obtain ⟨n₁, hn₁⟩ := hinf.nonempty
    obtain ⟨n₂, hn₂, hne⟩ := (hinf.sdiff (finite_singleton n₁)).nonempty
    exact hne (nat_injective (hs ⟨hn₂, nat_ne_infty n₂⟩ ⟨hn₁, nat_ne_infty n₁⟩))
  exact hAnt (hp A hAsub hApc)

end CompactUltrafilterTopology

/-! ### 2. `CompactUltrafilterDoubledCantor` -/

/-- `(ℕ ∪ {∞}) ⊔ C ⊔ C` (`C = ℕ → Bool`), giving a ZFC compact, T₁, non-Hausdorff, strongly
connected, dispersion-free biconnected, non-locally-connected space. -/
inductive CompactUltrafilterDoubledCantor : Type where
  /-- The compactifying point for the ultrafilter piece `ℕ`. -/
  | infty
  /-- A point of the free-ultrafilter copy of `ℕ`. -/
  | nat (n : ℕ)
  /-- A point of the open Cantor set copy `C_base`. -/
  | base (c : ℕ → Bool)
  /-- A point of the duplicate Cantor set copy `C_dup`. -/
  | dup (c : ℕ → Bool)

namespace CompactUltrafilterDoubledCantor

/-- Topology on `CompactUltrafilterDoubledCantor`. -/
instance instTopologicalSpace : TopologicalSpace CompactUltrafilterDoubledCantor where
  IsOpen U :=
    ((∃ n : ℕ, nat n ∈ U) → {n : ℕ | nat n ∈ U} ∈ (hyperfilter ℕ : Filter ℕ)) ∧
    (infty ∈ U → {n : ℕ | nat n ∉ U}.Finite) ∧
    IsOpen (base ⁻¹' U) ∧
    (∀ c : ℕ → Bool, dup c ∈ U →
      ∃ W : Set (ℕ → Bool), IsOpen W ∧ c ∈ W ∧
        (∀ c' ∈ W, dup c' ∈ U) ∧
        (∀ c' ∈ W, c' ≠ c → base c' ∈ U) ∧
        {n : ℕ | nat n ∈ U} ∈ (hyperfilter ℕ : Filter ℕ))
  isOpen_univ :=
    ⟨fun _ ↦ Filter.univ_mem, fun _ ↦ by simp, isOpen_univ,
     fun _ _ ↦ ⟨univ, isOpen_univ, mem_univ _, fun _ _ ↦ mem_univ _,
       fun _ _ _ ↦ mem_univ _, Filter.univ_mem⟩⟩
  isOpen_inter U₁ U₂ h₁ h₂ := by
    refine ⟨fun ⟨n, hn⟩ ↦ Filter.inter_mem (h₁.1 ⟨n, hn.1⟩) (h₂.1 ⟨n, hn.2⟩),
      fun hinf ↦ ?_, h₁.2.2.1.inter h₂.2.2.1, fun c hc ↦ ?_⟩
    · have hsub : {n : ℕ | nat n ∉ U₁ ∩ U₂} ⊆
          {n : ℕ | nat n ∉ U₁} ∪ {n : ℕ | nat n ∉ U₂} := fun n hn ↦
        or_iff_not_imp_left.mpr fun h1 h2 ↦ hn ⟨not_not.mp h1, h2⟩
      exact ((h₁.2.1 hinf.1).union (h₂.2.1 hinf.2)).subset hsub
    · obtain ⟨W₁, hW₁o, hcW₁, hd₁, hb₁, hu₁⟩ := h₁.2.2.2 c hc.1
      obtain ⟨W₂, hW₂o, hcW₂, hd₂, hb₂, hu₂⟩ := h₂.2.2.2 c hc.2
      exact ⟨W₁ ∩ W₂, hW₁o.inter hW₂o, ⟨hcW₁, hcW₂⟩,
        fun c' hc' ↦ ⟨hd₁ c' hc'.1, hd₂ c' hc'.2⟩,
        fun c' hc' hne ↦ ⟨hb₁ c' hc'.1 hne, hb₂ c' hc'.2 hne⟩,
        Filter.inter_mem hu₁ hu₂⟩
  isOpen_sUnion S hS := by
    refine ⟨fun ⟨n, U, hUS, hnU⟩ ↦
        Filter.mem_of_superset ((hS U hUS).1 ⟨n, hnU⟩) fun k hk ↦ ⟨U, hUS, hk⟩,
      fun ⟨U, hUS, hinfU⟩ ↦ ((hS U hUS).2.1 hinfU).subset fun k hk hkU ↦ hk ⟨U, hUS, hkU⟩,
      by rw [preimage_sUnion]; exact isOpen_biUnion fun U hUS ↦ (hS U hUS).2.2.1,
      fun c ⟨U, hUS, hcU⟩ ↦ ?_⟩
    obtain ⟨W, hWo, hcW, hd, hb, hu⟩ := (hS U hUS).2.2.2 c hcU
    exact ⟨W, hWo, hcW, fun c' hc' ↦ ⟨U, hUS, hd c' hc'⟩,
      fun c' hc' hne ↦ ⟨U, hUS, hb c' hc' hne⟩,
      Filter.mem_of_superset hu fun k hk ↦ ⟨U, hUS, hk⟩⟩

theorem isOpen_iff {U : Set CompactUltrafilterDoubledCantor} :
    IsOpen U ↔
      ((∃ n : ℕ, nat n ∈ U) → {n : ℕ | nat n ∈ U} ∈ (hyperfilter ℕ : Filter ℕ)) ∧
      (infty ∈ U → {n : ℕ | nat n ∉ U}.Finite) ∧
      IsOpen (base ⁻¹' U) ∧
      (∀ c : ℕ → Bool, dup c ∈ U →
        ∃ W : Set (ℕ → Bool), IsOpen W ∧ c ∈ W ∧
          (∀ c' ∈ W, dup c' ∈ U) ∧
          (∀ c' ∈ W, c' ≠ c → base c' ∈ U) ∧
          {n : ℕ | nat n ∈ U} ∈ (hyperfilter ℕ : Filter ℕ)) :=
  Iff.rfl

instance : Nonempty CompactUltrafilterDoubledCantor := ⟨infty⟩

instance : Nontrivial CompactUltrafilterDoubledCantor := ⟨⟨infty, nat 0, fun h ↦ by cases h⟩⟩

/-- `base : (ℕ → Bool) → CompactUltrafilterDoubledCantor` is continuous. -/
theorem continuous_base : Continuous base :=
  continuous_def.mpr fun _ hU ↦ hU.2.2.1

/-- `dup : (ℕ → Bool) → CompactUltrafilterDoubledCantor` is continuous. -/
theorem continuous_dup : Continuous dup := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  intro c hc
  obtain ⟨W, hWo, hcW, hd, -, -⟩ := hU.2.2.2 c hc
  exact ⟨W, hd, hWo, hcW⟩

/-- `CompactUltrafilterDoubledCantor` is T₁. -/
instance t1Space : T1Space CompactUltrafilterDoubledCantor := by
  refine ⟨fun x ↦ isOpen_compl_iff.mp ?_⟩
  cases x with
  | infty =>
    have hnat_mem : {n : ℕ | nat n ∈ ({infty}ᶜ : Set CompactUltrafilterDoubledCantor)} ∈
        (hyperfilter ℕ : Filter ℕ) :=
      Filter.mem_of_superset Filter.univ_mem fun _ _ h ↦ by cases h
    have hbase : base ⁻¹' ({infty}ᶜ : Set CompactUltrafilterDoubledCantor) = univ := by
      ext c; simp
    refine ⟨fun _ ↦ hnat_mem, fun h ↦ (h rfl).elim, hbase ▸ isOpen_univ,
      fun c _ ↦ ⟨univ, isOpen_univ, mem_univ c, (fun _ _ h ↦ by cases h),
        (fun _ _ _ h ↦ by cases h), hnat_mem⟩⟩
  | nat m =>
    have hcof : ({n : ℕ | nat n ∉ ({nat m}ᶜ : Set CompactUltrafilterDoubledCantor)}).Finite := by
      refine (finite_singleton m).subset fun n hn ↦ ?_
      simp only [mem_ofPred_eq, mem_compl_iff, mem_singleton_iff, not_not, nat.injEq] at hn
      exact hn
    have hmem : {n : ℕ | nat n ∈ ({nat m}ᶜ : Set CompactUltrafilterDoubledCantor)} ∈
        (hyperfilter ℕ : Filter ℕ) :=
      hyperfilter_le_cofinite (mem_cofinite.mpr hcof)
    have hbase : base ⁻¹' ({nat m}ᶜ : Set CompactUltrafilterDoubledCantor) = univ := by
      ext c; simp
    refine ⟨fun _ ↦ hmem, fun _ ↦ hcof, hbase ▸ isOpen_univ,
      fun c _ ↦ ⟨univ, isOpen_univ, mem_univ c, (fun _ _ h ↦ by cases h),
        (fun _ _ _ h ↦ by cases h), hmem⟩⟩
  | base c₀ =>
    have hnat_mem : {n : ℕ | nat n ∈ ({base c₀}ᶜ : Set CompactUltrafilterDoubledCantor)} ∈
        (hyperfilter ℕ : Filter ℕ) :=
      Filter.mem_of_superset Filter.univ_mem fun _ _ h ↦ by cases h
    refine ⟨fun _ ↦ hnat_mem, fun _ ↦ by simp,
      by
        have heq : base ⁻¹' ({base c₀}ᶜ : Set CompactUltrafilterDoubledCantor) = {c₀}ᶜ := by
          ext c; simp
        rw [heq]; exact isClosed_singleton.isOpen_compl,
      fun c _ ↦ ?_⟩
    by_cases hcc : c = c₀
    · subst hcc
      exact ⟨univ, isOpen_univ, mem_univ c, (fun _ _ h ↦ by cases h),
        (fun c' _ hne h ↦ hne (base.inj h)), hnat_mem⟩
    · exact ⟨{c₀}ᶜ, isClosed_singleton.isOpen_compl, hcc, (fun _ _ h ↦ by cases h),
        (fun c' hc' _ h ↦ hc' (base.inj h)), hnat_mem⟩
  | dup c₀ =>
    have hnat_mem : {n : ℕ | nat n ∈ ({dup c₀}ᶜ : Set CompactUltrafilterDoubledCantor)} ∈
        (hyperfilter ℕ : Filter ℕ) :=
      Filter.mem_of_superset Filter.univ_mem fun _ _ h ↦ by cases h
    have hbase : base ⁻¹' ({dup c₀}ᶜ : Set CompactUltrafilterDoubledCantor) = univ := by
      ext c; simp
    refine ⟨fun _ ↦ hnat_mem, fun _ ↦ by simp, hbase ▸ isOpen_univ, fun c hc ↦ ?_⟩
    have hcc : c ≠ c₀ := fun h ↦ hc (congrArg dup h)
    exact ⟨{c₀}ᶜ, isClosed_singleton.isOpen_compl, hcc, fun c' hc' h ↦ hc' (dup.inj h),
      (fun _ _ _ h ↦ by cases h), hnat_mem⟩

/-- `CompactUltrafilterDoubledCantor` is compact. -/
instance compactSpace : CompactSpace CompactUltrafilterDoubledCantor := by
  rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
  intro ι U hUo hUcov
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hUcov (mem_univ infty))
  have hfin_nat : (nat '' {n : ℕ | nat n ∉ U i₀}).Finite := (hUo i₀).2.1 hi₀ |>.image nat
  obtain ⟨s₁, hs₁⟩ := hfin_nat.isCompact.elim_finite_subcover U hUo fun x _ ↦ hUcov (mem_univ x)
  have hcomp_base : IsCompact (range base) := by
    rw [← image_univ]; exact isCompact_univ.image continuous_base
  obtain ⟨s₂, hs₂⟩ := hcomp_base.elim_finite_subcover U hUo fun x _ ↦ hUcov (mem_univ x)
  have hcomp_dup : IsCompact (range dup) := by
    rw [← image_univ]; exact isCompact_univ.image continuous_dup
  obtain ⟨s₃, hs₃⟩ := hcomp_dup.elim_finite_subcover U hUo fun x _ ↦ hUcov (mem_univ x)
  classical
  refine ⟨insert i₀ (s₁ ∪ s₂ ∪ s₃), fun x _ ↦ ?_⟩
  cases x with
  | infty => exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hi₀⟩
  | nat n =>
    by_cases hn : nat n ∈ U i₀
    · exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hn⟩
    · obtain ⟨i, hi, hni⟩ := mem_iUnion₂.mp (hs₁ ⟨n, hn, rfl⟩)
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_union_left _ hi)), hni⟩
  | base c =>
    obtain ⟨i, hi, hci⟩ := mem_iUnion₂.mp (hs₂ ⟨c, rfl⟩)
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_right _ hi)), hci⟩
  | dup c =>
    obtain ⟨i, hi, hci⟩ := mem_iUnion₂.mp (hs₃ ⟨c, rfl⟩)
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem (Finset.mem_union_right _ hi), hci⟩

/-- `CompactUltrafilterDoubledCantor` is not Hausdorff: `nat 0` and `nat 1` cannot be separated. -/
theorem not_t2Space : ¬T2Space CompactUltrafilterDoubledCantor := by
  intro _
  obtain ⟨U, V, hUo, hVo, h0, h1, hdisj⟩ := t2_separation (show nat 0 ≠ nat 1 by simp)
  obtain ⟨n, hnU, hnV⟩ := Filter.nonempty_of_mem (Filter.inter_mem (hUo.1 ⟨0, h0⟩) (hVo.1 ⟨1, h1⟩))
  exact Set.disjoint_left.mp hdisj hnU hnV

/-- `ℕ → Bool` has no isolated points. -/
private theorem cantor_exists_ne_of_isOpen {W : Set (ℕ → Bool)} (hWo : IsOpen W)
    {c : ℕ → Bool} (hcW : c ∈ W) : ∃ c' ∈ W, c' ≠ c := by
  obtain ⟨I, U, hUo, hsub⟩ := isOpen_pi_iff.mp hWo c hcW
  let N : ℕ := I.sup id + 1
  have hN : N ∉ I := fun h ↦ by
    have : N ≤ I.sup id := Finset.le_sup (f := id) h
    omega
  let c' : ℕ → Bool := Function.update c N (!c N)
  refine ⟨c', hsub ?_, fun h ↦ ?_⟩
  · intro i hi
    have hiN : i ≠ N := fun h ↦ hN (h ▸ hi)
    simpa [c', hiN] using (hUo i hi).2
  · have := congrFun h N
    simp [c'] at this

/-- `CompactUltrafilterDoubledCantor` is strongly connected. -/
instance stronglyConnectedSpace : StronglyConnectedSpace CompactUltrafilterDoubledCantor := by
  refine ⟨fun f x y ↦ ?_⟩
  have hnat : ∀ n : ℕ, f (nat n) = f (nat 0) := by
    intro n
    by_contra hne
    obtain ⟨U, V, hUo, hVo, hfn, hf0, hdisj⟩ := t2_separation hne
    obtain ⟨k, hk1, hk2⟩ :=
      Filter.nonempty_of_mem (Filter.inter_mem ((hUo.preimage f.continuous).1 ⟨n, hfn⟩)
        ((hVo.preimage f.continuous).1 ⟨0, hf0⟩))
    exact Set.disjoint_left.mp hdisj hk1 hk2
  have hinfty : f infty = f (nat 0) := by
    by_contra hne
    obtain ⟨U, V, hUo, hVo, hfi, hf0, hdisj⟩ := t2_separation hne
    have hfin : ({n : ℕ | f (nat n) ∈ U}ᶜ : Set ℕ).Finite := (hUo.preimage f.continuous).2.1 hfi
    have hu := (hVo.preimage f.continuous).1 ⟨0, hf0⟩
    have hcof : {n : ℕ | f (nat n) ∈ U} ∈ (hyperfilter ℕ : Filter ℕ) :=
      hyperfilter_le_cofinite (mem_cofinite.mpr hfin)
    obtain ⟨k, hk1, hk2⟩ := Filter.nonempty_of_mem (Filter.inter_mem hcof hu)
    exact Set.disjoint_left.mp hdisj hk1 hk2
  have hdup : ∀ c : ℕ → Bool, f (dup c) = f (nat 0) := by
    intro c
    by_contra hne
    obtain ⟨U, V, hUo, hVo, hfc, hf0, hdisj⟩ := t2_separation hne
    obtain ⟨-, -, -, -, -, huU⟩ := (hUo.preimage f.continuous).2.2.2 c hfc
    have huV := (hVo.preimage f.continuous).1 ⟨0, hf0⟩
    obtain ⟨k, hk1, hk2⟩ := Filter.nonempty_of_mem (Filter.inter_mem huU huV)
    exact Set.disjoint_left.mp hdisj hk1 hk2
  have hbase : ∀ c : ℕ → Bool, f (base c) = f (nat 0) := by
    intro c
    rw [← hdup c]
    by_contra hne
    obtain ⟨U, V, hUo, hVo, hfb, hfd, hdisj⟩ := t2_separation hne
    have hWb : IsOpen (base ⁻¹' (f ⁻¹' U)) := (hUo.preimage f.continuous).2.2.1
    obtain ⟨Wd, hWdo, hcWd, -, hbd, -⟩ := (hVo.preimage f.continuous).2.2.2 c hfd
    obtain ⟨c', ⟨hc'b, hc'd⟩, hne'⟩ := cantor_exists_ne_of_isOpen (hWb.inter hWdo) ⟨hfb, hcWd⟩
    exact Set.disjoint_left.mp hdisj hc'b (hbd c' hc'd hne')
  have hall : ∀ z : CompactUltrafilterDoubledCantor, f z = f (nat 0) := fun z ↦ by
    cases z with
    | infty => exact hinfty
    | nat n => exact hnat n
    | base c => exact hbase c
    | dup c => exact hdup c
  exact (hall x).trans (hall y).symm

/-- Coordinate slices of `ℕ → Bool` are open. -/
private theorem isOpen_coord_eq (k : ℕ) (b : Bool) : IsOpen {c : ℕ → Bool | c k = b} :=
  (isOpen_discrete ({b} : Set Bool)).preimage (continuous_apply (A := fun _ : ℕ ↦ Bool) k)

/-- Complements of coordinate slices of `ℕ → Bool` are open. -/
private theorem isOpen_coord_ne (k : ℕ) (b : Bool) : IsOpen {c : ℕ → Bool | c k ≠ b} :=
  (isOpen_discrete ({b}ᶜ : Set Bool)).preimage (continuous_apply (A := fun _ : ℕ ↦ Bool) k)

/-- Lifting an open Cantor subset along both `base` and `dup` together with a hyperfilter subset
of `ℕ` produces an open set of `CompactUltrafilterDoubledCantor`. -/
private theorem isOpen_cantor_union_nat {W : Set (ℕ → Bool)} (hWo : IsOpen W)
    {A : Set ℕ} (hA : A ∈ (hyperfilter ℕ : Filter ℕ)) :
    IsOpen (base '' W ∪ dup '' W ∪ nat '' A) := by
  refine ⟨fun _ ↦ Filter.mem_of_superset hA fun n hn ↦ Or.inr ⟨n, hn, rfl⟩,
    (fun h ↦ by rcases h with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h),
    ?_, fun c hc ↦ ?_⟩
  · have heq : base ⁻¹' (base '' W ∪ dup '' W ∪ nat '' A) = W := by
      ext c
      simp only [mem_preimage, mem_union, mem_image]
      constructor
      · rintro ((⟨c', hc', h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩)
        · exact base.inj h ▸ hc'
        · cases h
        · cases h
      · intro hc; exact Or.inl (Or.inl ⟨c, hc, rfl⟩)
    rw [heq]; exact hWo
  · have hcW : c ∈ W := by
      rcases hc with (⟨_, _, h⟩ | ⟨c', hc', h⟩) | ⟨_, _, h⟩
      · cases h
      · exact dup.inj h ▸ hc'
      · cases h
    exact ⟨W, hWo, hcW, fun c' hc' ↦ Or.inl (Or.inr ⟨c', hc', rfl⟩),
      fun c' hc' _ ↦ Or.inl (Or.inl ⟨c', hc', rfl⟩),
      Filter.mem_of_superset hA fun n hn ↦ Or.inr ⟨n, hn, rfl⟩⟩

/-- `CompactUltrafilterDoubledCantor` is not locally connected: `range base` is an open totally
disconnected subspace with no isolated points. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace CompactUltrafilterDoubledCantor := by
  intro hLC
  have hopen_base : IsOpen (range base) := by
    have hbase : base ⁻¹' (range base) = univ := by ext c; simp
    exact ⟨(fun ⟨_, _, h⟩ ↦ by cases h), (fun ⟨_, h⟩ ↦ by cases h), hbase ▸ isOpen_univ,
      (fun _ ⟨_, h⟩ ↦ by cases h)⟩
  let c₀ : ℕ → Bool := fun _ ↦ false
  obtain ⟨V, ⟨hVo, hc₀V, hVconn⟩, hVsub⟩ :=
    (hLC.open_connected_basis (base c₀)).mem_iff.mp (hopen_base.mem_nhds ⟨c₀, rfl⟩)
  have hVpre_open : IsOpen (base ⁻¹' V) := hVo.2.2.1
  obtain ⟨c₁, hc₁V, hc₁ne⟩ := cantor_exists_ne_of_isOpen hVpre_open hc₀V
  -- `ℕ → Bool` is totally disconnected, so `base ⁻¹' V` cannot be preconnected
  obtain ⟨k, hk⟩ : ∃ k : ℕ, c₁ k ≠ c₀ k := by
    by_contra h; push Not at h; exact hc₁ne (funext h)
  let G : Set CompactUltrafilterDoubledCantor := base '' {c : ℕ → Bool | c k = c₀ k}
  let H : Set CompactUltrafilterDoubledCantor := base '' {c : ℕ → Bool | c k ≠ c₀ k}
  have hGo : IsOpen G := by
    refine ⟨(fun ⟨_, _, _, h⟩ ↦ by cases h), (fun ⟨_, _, h⟩ ↦ by cases h), ?_,
      (fun _ ⟨_, _, h⟩ ↦ by cases h)⟩
    have heq : base ⁻¹' G = {c : ℕ → Bool | c k = c₀ k} := by
      ext c; simp [G]
    rw [heq]
    exact isOpen_coord_eq k (c₀ k)
  have hHo : IsOpen H := by
    refine ⟨(fun ⟨_, _, _, h⟩ ↦ by cases h), (fun ⟨_, _, h⟩ ↦ by cases h), ?_,
      (fun _ ⟨_, _, h⟩ ↦ by cases h)⟩
    have heq : base ⁻¹' H = {c : ℕ → Bool | c k ≠ c₀ k} := by
      ext c; simp [H]
    rw [heq]
    exact isOpen_coord_ne k (c₀ k)
  have hcov : V ⊆ G ∪ H := by
    intro x hxV
    obtain ⟨c, rfl⟩ := hVsub hxV
    by_cases h : c k = c₀ k
    · exact Or.inl ⟨c, h, rfl⟩
    · exact Or.inr ⟨c, h, rfl⟩
  obtain ⟨x, -, hxG, hxH⟩ := hVconn.isPreconnected G H hGo hHo hcov
    ⟨base c₀, hc₀V, c₀, rfl, rfl⟩ ⟨base c₁, hc₁V, c₁, hk, rfl⟩
  obtain ⟨c, hc1, rfl⟩ := hxG
  obtain ⟨c', hc2, heq⟩ := hxH
  exact hc2 (base.inj heq ▸ hc1)

/-- Every nondegenerate connected subset of `CompactUltrafilterDoubledCantor` meets `ℕ` in a
member of `hyperfilter ℕ`. -/
private theorem nat_trace_mem_hyperfilter {S : Set CompactUltrafilterDoubledCantor}
    (hS : IsPreconnected S) (hnt : ¬S.Subsingleton) :
    {n : ℕ | nat n ∈ S} ∈ (hyperfilter ℕ : Filter ℕ) := by
  by_contra hnot
  have hA : {n : ℕ | nat n ∉ S} ∈ (hyperfilter ℕ : Filter ℕ) :=
    (hyperfilter ℕ).mem_or_compl_mem {n : ℕ | nat n ∈ S} |>.resolve_left hnot
  have hpcS : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  have hno_iso : ∀ x ∈ S, ∀ U : Set CompactUltrafilterDoubledCantor,
      IsOpen U → U ∩ S = {x} → False := by
    intro x hxS U hUo hUS
    have hclopen : IsClopen ((Subtype.val : S → CompactUltrafilterDoubledCantor) ⁻¹' {x}) := by
      refine ⟨isClosed_singleton.preimage continuous_subtype_val, ?_⟩
      have heq : (Subtype.val : S → CompactUltrafilterDoubledCantor) ⁻¹' {x} =
          (Subtype.val : S → CompactUltrafilterDoubledCantor) ⁻¹' U := by
        ext ⟨y, hy⟩
        simp only [mem_preimage, mem_singleton_iff]
        exact ⟨fun h ↦ h ▸ (hUS ▸ mem_singleton x).1, fun h ↦ mem_singleton_iff.mp (hUS ▸ ⟨h, hy⟩)⟩
      rw [heq]
      exact hUo.preimage continuous_subtype_val
    rcases isClopen_iff.mp hclopen with hemp | huniv
    · have : (⟨x, hxS⟩ : S) ∈ (∅ : Set S) := by rw [← hemp]; rfl
      exact this
    · apply hnt
      intro a ha b hb
      have ha' : a = x := by
        have : (⟨a, ha⟩ : S) ∈ Subtype.val ⁻¹' ({x} : Set CompactUltrafilterDoubledCantor) := by
          rw [huniv]; trivial
        exact this
      have hb' : b = x := by
        have : (⟨b, hb⟩ : S) ∈ Subtype.val ⁻¹' ({x} : Set CompactUltrafilterDoubledCantor) := by
          rw [huniv]; trivial
        exact this
      exact ha'.trans hb'.symm
  -- Step 1: S ∩ range nat = ∅
  have hno_nat : ∀ k : ℕ, nat k ∉ S := by
    intro k hkS
    let U : Set CompactUltrafilterDoubledCantor := nat '' ({n : ℕ | nat n ∉ S} ∪ {k})
    have hUo : IsOpen U := by
      refine ⟨fun _ ↦ Filter.mem_of_superset hA fun n hn ↦ ⟨n, Or.inl hn, rfl⟩,
        (fun ⟨_, _, h⟩ ↦ by cases h), by
          have : base ⁻¹' U = ∅ := by ext c; simp [U]
          rw [this]; exact isOpen_empty,
        (fun _ ⟨_, _, h⟩ ↦ by cases h)⟩
    refine hno_iso (nat k) hkS U hUo ?_
    ext x
    simp only [U, mem_inter_iff, mem_image, mem_union, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨⟨n, hn | rfl, rfl⟩, hxS⟩
      · exact (hn hxS).elim
      · rfl
    · rintro rfl; exact ⟨⟨k, Or.inr rfl, rfl⟩, hkS⟩
  -- Step 2: infty ∉ S
  have hno_infty : infty ∉ S := by
    intro hinfS
    let U : Set CompactUltrafilterDoubledCantor := insert infty (range nat)
    have hUo : IsOpen U := by
      refine ⟨fun _ ↦ Filter.mem_of_superset Filter.univ_mem fun n _ ↦ Or.inr ⟨n, rfl⟩,
        fun _ ↦ finite_empty.subset fun n hn ↦ (hn (Or.inr ⟨n, rfl⟩)).elim,
        by
          have : base ⁻¹' U = ∅ := by ext c; simp [U]
          rw [this]; exact isOpen_empty,
        (fun _ h ↦ by rcases h with h | ⟨_, h⟩ <;> cases h)⟩
    refine hno_iso infty hinfS U hUo ?_
    ext x
    simp only [U, mem_inter_iff, mem_insert_iff, mem_range, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | ⟨n, rfl⟩, hxS⟩
      · rfl
      · exact (hno_nat n hxS).elim
    · rintro rfl; exact ⟨Or.inl rfl, hinfS⟩
  -- Step 3: S ⊆ range base ∪ range dup; clopen slices of ℕ → Bool force constant coordinate
  have hS_cantor : ∀ x ∈ S, ∃ c : ℕ → Bool, x = base c ∨ x = dup c := by
    intro x hxS
    cases x with
    | infty => exact (hno_infty hxS).elim
    | nat n => exact (hno_nat n hxS).elim
    | base c => exact ⟨c, Or.inl rfl⟩
    | dup c => exact ⟨c, Or.inr rfl⟩
  let coord : CompactUltrafilterDoubledCantor → (ℕ → Bool) := fun
    | .base c => c
    | .dup c => c
    | _ => fun _ ↦ false
  have hcoord_const : ∀ x ∈ S, ∀ y ∈ S, coord x = coord y := by
    intro x hxS y hyS
    funext k
    by_contra hne
    let U₁ : Set CompactUltrafilterDoubledCantor :=
      base '' {c : ℕ → Bool | c k = coord x k} ∪
        dup '' {c : ℕ → Bool | c k = coord x k} ∪
        nat '' {n : ℕ | nat n ∉ S}
    let U₂ : Set CompactUltrafilterDoubledCantor :=
      base '' {c : ℕ → Bool | c k ≠ coord x k} ∪
        dup '' {c : ℕ → Bool | c k ≠ coord x k} ∪
        nat '' {n : ℕ | nat n ∉ S}
    have hU₁o : IsOpen U₁ := isOpen_cantor_union_nat (isOpen_coord_eq k (coord x k)) hA
    have hU₂o : IsOpen U₂ := isOpen_cantor_union_nat (isOpen_coord_ne k (coord x k)) hA
    have hcov : S ⊆ U₁ ∪ U₂ := fun z hzS ↦ by
      obtain ⟨c, rfl | rfl⟩ := hS_cantor z hzS
      · by_cases h : c k = coord x k
        · exact Or.inl (Or.inl (Or.inl ⟨c, h, rfl⟩))
        · exact Or.inr (Or.inl (Or.inl ⟨c, h, rfl⟩))
      · by_cases h : c k = coord x k
        · exact Or.inl (Or.inl (Or.inr ⟨c, h, rfl⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨c, h, rfl⟩))
    have hxU₁ : x ∈ U₁ := by
      obtain ⟨c, rfl | rfl⟩ := hS_cantor x hxS
      · exact Or.inl (Or.inl ⟨c, rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨c, rfl, rfl⟩)
    have hyU₂ : y ∈ U₂ := by
      obtain ⟨c, rfl | rfl⟩ := hS_cantor y hyS
      · exact Or.inl (Or.inl ⟨c, Ne.symm hne, rfl⟩)
      · exact Or.inl (Or.inr ⟨c, Ne.symm hne, rfl⟩)
    obtain ⟨z, hzS, hz₁, hz₂⟩ := hS U₁ U₂ hU₁o hU₂o hcov ⟨x, hxS, hxU₁⟩ ⟨y, hyS, hyU₂⟩
    obtain ⟨c, rfl | rfl⟩ := hS_cantor z hzS
    · have h1 : c k = coord x k := by
        rcases hz₁ with (⟨c', hc', h⟩ | ⟨_, -, h⟩) | ⟨_, -, h⟩
        · exact base.inj h ▸ hc'
        · cases h
        · cases h
      have h2 : c k ≠ coord x k := by
        rcases hz₂ with (⟨c', hc', h⟩ | ⟨_, -, h⟩) | ⟨_, -, h⟩
        · exact base.inj h ▸ hc'
        · cases h
        · cases h
      exact h2 h1
    · have h1 : c k = coord x k := by
        rcases hz₁ with (⟨_, -, h⟩ | ⟨c', hc', h⟩) | ⟨_, -, h⟩
        · cases h
        · exact dup.inj h ▸ hc'
        · cases h
      have h2 : c k ≠ coord x k := by
        rcases hz₂ with (⟨_, -, h⟩ | ⟨c', hc', h⟩) | ⟨_, -, h⟩
        · cases h
        · exact dup.inj h ▸ hc'
        · cases h
      exact h2 h1
  -- Step 4: S ⊆ {base c, dup c}, which is discrete (contradicts ¬S.Subsingleton)
  have hS_ne : S.Nonempty := by
    by_contra hemp
    exact hnt (not_nonempty_iff_eq_empty.mp hemp ▸ subsingleton_empty)
  obtain ⟨x₀, hx₀S⟩ := hS_ne
  obtain ⟨c₀, hbase_or_dup⟩ := hS_cantor x₀ hx₀S
  have hc₀_eq : coord x₀ = c₀ := by rcases hbase_or_dup with rfl | rfl <;> rfl
  have hS_pair : S ⊆ {base c₀, dup c₀} := fun z hzS ↦ by
    obtain ⟨c, rfl | rfl⟩ := hS_cantor z hzS
    · have hcc : c = c₀ := (hcoord_const (base c) hzS x₀ hx₀S).trans hc₀_eq
      exact Or.inl (congrArg base hcc)
    · have hcc : c = c₀ := (hcoord_const (dup c) hzS x₀ hx₀S).trans hc₀_eq
      exact Or.inr (congrArg dup hcc)
  have hopen_base : IsOpen (range base) := by
    have hbase : base ⁻¹' (range base) = univ := by ext c; simp
    exact ⟨(fun ⟨_, _, h⟩ ↦ by cases h), (fun ⟨_, h⟩ ↦ by cases h), hbase ▸ isOpen_univ,
      (fun _ ⟨_, h⟩ ↦ by cases h)⟩
  by_cases hbS : base c₀ ∈ S
  · refine hno_iso (base c₀) hbS (range base) hopen_base ?_
    ext z
    simp only [mem_inter_iff, mem_range, mem_singleton_iff]
    constructor
    · rintro ⟨⟨c, rfl⟩, hzS⟩
      rcases hS_pair hzS with h | h
      · exact h
      · cases h
    · rintro rfl; exact ⟨⟨c₀, rfl⟩, hbS⟩
  · apply hnt
    intro a ha b hb
    have ha' : a = dup c₀ := (hS_pair ha).resolve_left fun h ↦ hbS (h ▸ ha)
    have hb' : b = dup c₀ := (hS_pair hb).resolve_left fun h ↦ hbS (h ▸ hb)
    exact ha'.trans hb'.symm

/-- `CompactUltrafilterDoubledCantor` is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace CompactUltrafilterDoubledCantor := by
  have : PreconnectedSpace CompactUltrafilterDoubledCantor := by
    refine preconnectedSpace_iff_clopen.mpr fun U hcl ↦ ?_
    classical
    let f : C(CompactUltrafilterDoubledCantor, ℝ) :=
      ⟨fun x ↦ if x ∈ U then (1 : ℝ) else 0, by
        rw [continuous_def]
        intro V _
        have hEq : (fun x ↦ if x ∈ U then (1 : ℝ) else 0) ⁻¹' V =
            (if (1 : ℝ) ∈ V then U else ∅) ∪ (if (0 : ℝ) ∈ V then Uᶜ else ∅) := by
          ext x
          by_cases hx : x ∈ U <;> simp [hx]
        rw [hEq]
        apply IsOpen.union
        · split_ifs
          · exact hcl.isOpen
          · exact isOpen_empty
        · split_ifs
          · exact hcl.isClosed.isOpen_compl
          · exact isOpen_empty⟩
    by_cases h0 : infty ∈ U
    · right
      apply eq_univ_of_forall
      intro x
      have heq := StronglyConnectedSpace.apply_eq_apply f x infty
      by_contra hx
      simp [f, hx, h0] at heq
    · left
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have heq := StronglyConnectedSpace.apply_eq_apply f x infty
      simp [f, hx, h0] at heq
  refine ⟨fun S T hS hT hdisj _ ↦ ?_⟩
  by_contra h
  push Not at h
  have hSm := nat_trace_mem_hyperfilter hS (not_subsingleton_iff.mpr h.1)
  have hTm := nat_trace_mem_hyperfilter hT (not_subsingleton_iff.mpr h.2)
  obtain ⟨n, hnS, hnT⟩ := Filter.nonempty_of_mem (Filter.inter_mem hSm hTm)
  exact Set.disjoint_left.mp hdisj hnS hnT

/-- `CompactUltrafilterDoubledCantor` has no dispersion point. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint CompactUltrafilterDoubledCantor := by
  intro ⟨p, hp⟩
  let A : Set CompactUltrafilterDoubledCantor := {x | ∃ n : ℕ, x = nat n ∧ nat n ≠ p}
  have hAsub : A ⊆ {p}ᶜ := fun _ ⟨_, hx, hne⟩ ↦ hx ▸ hne
  have hApc : IsPreconnected A := by
    intro U V hUo hVo _ ⟨_, ⟨m, rfl, _⟩, hmU⟩ ⟨_, ⟨k, rfl, _⟩, hkV⟩
    have hne_p : {n : ℕ | nat n ≠ p} ∈ (hyperfilter ℕ : Filter ℕ) := by
      cases p with
      | nat m₀ =>
        have hcof : ({n : ℕ | nat n ≠ nat m₀}ᶜ : Set ℕ).Finite := by
          refine (finite_singleton m₀).subset fun n hn ↦ ?_
          simp only [mem_compl_iff, mem_ofPred_eq, not_not, nat.injEq] at hn
          exact hn
        exact hyperfilter_le_cofinite (mem_cofinite.mpr hcof)
      | infty => exact Filter.mem_of_superset Filter.univ_mem fun _ _ h ↦ by cases h
      | base _ => exact Filter.mem_of_superset Filter.univ_mem fun _ _ h ↦ by cases h
      | dup _ => exact Filter.mem_of_superset Filter.univ_mem fun _ _ h ↦ by cases h
    obtain ⟨n, ⟨hnU, hnV⟩, hnp⟩ :=
      Filter.nonempty_of_mem
        (Filter.inter_mem (Filter.inter_mem (hUo.1 ⟨m, hmU⟩) (hVo.1 ⟨k, hkV⟩)) hne_p)
    exact ⟨nat n, ⟨n, rfl, hnp⟩, hnU, hnV⟩
  have hAnt : ¬A.Subsingleton := by
    intro hs
    have hinf : ({n : ℕ | nat n ≠ p}).Infinite := by
      cases p with
      | nat m₀ =>
        have : {n : ℕ | nat n ≠ nat m₀} = ({m₀}ᶜ : Set ℕ) := by ext n; simp [nat.injEq]
        rw [this]; exact (finite_singleton m₀).infinite_compl
      | infty => exact infinite_univ.mono fun _ _ h ↦ by cases h
      | base _ => exact infinite_univ.mono fun _ _ h ↦ by cases h
      | dup _ => exact infinite_univ.mono fun _ _ h ↦ by cases h
    obtain ⟨n₁, hn₁⟩ := hinf.nonempty
    obtain ⟨n₂, hn₂, hne⟩ := (hinf.sdiff (finite_singleton n₁)).nonempty
    exact hne (nat.inj (hs ⟨n₂, rfl, hn₂⟩ ⟨n₁, rfl, hn₁⟩))
  exact hAnt (hp A hAsub hApc)

end CompactUltrafilterDoubledCantor

end TopologyByExample
