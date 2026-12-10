/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Operators.OpenExtension
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffProperties
public import LeanPool.TopologyByExample.Theorems.DomainTheoryCore
public import LeanPool.TopologyByExample.Theorems.HasClosedPoint
public import LeanPool.TopologyByExample.Theorems.RightOrderSourceRepresentatives

/-!
# Sharpenings and Counterexamples from Open-Problem Triage Batch 3

This module formalizes eight knock-out results from Batch 3:

1. `indiscrete_not_subsingleton_not_hasClosedPoint`: no indiscrete space with at least two points
   has a closed point (using `¬ Subsingleton X` rather than a side condition so it fires on all
   indiscrete space profiles directly, knocking out `compact => has-closed-point` without `T0`).
2. `finite_fSpace`: every finite space is an F-space (dropping `T1Space`).
3. `finite_scottTopologySpace`: every finite space has the Scott topology of its specialisation
   preorder (dropping `T0Space`).
4. `OpenExtension.sequentiallyCompactSpace`: the open extension of any space is sequentially
   compact (every sequence converges to the top point).
5. `OpenExtension.containsBetaNat_of_containsBetaNat`: if `X` contains a copy of `βℕ`, then so does
   `OpenExtension X` (via the open embedding `OpenExtension.some`, knocking out
   `contains-beta-nat => ~sequentially-compact` without `T2Space`).
6–8. `rightOrderRationalUnitInterval_cSpace`, `rightOrderRationalUnitInterval_coherentSpace`, and
   `rightOrderRationalUnitInterval_not_prespectralSpace`: the right order topology on
   `[0, 1] ∩ ℚ` is a countable, compact, coherent C-space without a basis of compact open sets
   (knocking out four `non-hausdorff-domain-theory` size-3 frontier triples and dropping `sober`
   from `countable, compact, locally-compact, coherent => compact-open-basis`).

This file was written by Antigravity (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

/-! ## 1. Indiscrete non-subsingleton spaces have no closed point -/

/-- No indiscrete space with at least two points (`¬ Subsingleton X`) has a closed point. -/
theorem indiscrete_not_subsingleton_not_hasClosedPoint
    {X : Type*} [TopologicalSpace X] [IndiscreteTopology X] (hns : ¬ Subsingleton X) :
    ¬ HasClosedPoint X := by
  have : Nontrivial X := not_subsingleton_iff_nontrivial.mp hns
  intro ⟨x, hx⟩
  obtain ⟨y, hy⟩ := exists_ne x
  rcases (_root_.IndiscreteTopology.isOpen_iff ({x} : Set X)ᶜ).mp hx.isOpen_compl with h | h
  · have : y ∈ ({x} : Set X)ᶜ := hy
    rw [h] at this
    exact this
  · have : x ∈ ({x} : Set X)ᶜ := by rw [h]; trivial
    exact this rfl

/-! ## 2. Every finite space is an F-space (without `T1Space`) -/

/-- Every finite topological space is an F-space: the cozero set of any continuous real-valued
function is closed (being the preimage of a finite subset of `ℝ`). -/
theorem finite_fSpace {X : Type*} [TopologicalSpace X] [Finite X] : FSpace X where
  out f g hdisj := by
    have hclosed : ∀ h : C(X, ℝ), IsClosed {x : X | h x ≠ 0} := fun h ↦ by
      have heq : {x : X | h x ≠ 0} = h ⁻¹' (Set.range h \ {0}) := by
        ext x
        simp
      rw [heq]
      exact ((Set.finite_range h).sdiff.isClosed).preimage h.continuous
    rwa [(hclosed f).closure_eq, (hclosed g).closure_eq]

/-! ## 3. Every finite space has the Scott topology (without `T0Space`) -/

/-- Every finite topological space has the Scott topology of its specialisation preorder, without
assuming `T0Space`. -/
theorem finite_scottTopologySpace {X : Type*} [TopologicalSpace X] [Finite X] :
    ScottTopologySpace X where
  isOpen_iff_isScottOpenSpec U := by
    constructor
    · intro hU
      refine ⟨isSaturated_iff_forall_specLE.mpr fun x hx y hxy ↦
        specLE_iff_forall_isOpen.mp hxy U hU hx, ?_⟩
      intro D hDne hDdir s hs hsU
      have hDfin : D.Finite := Set.toFinite D
      -- Every nonempty finite subset of `D` has a `SpecLE`-upper bound inside `D`.
      have hex_fin : ∀ t : Finset X, t.Nonempty → (∀ x ∈ t, x ∈ D) →
          ∃ m ∈ D, ∀ d ∈ t, SpecLE d m := by
        intro t
        induction t using Finset.cons_induction with
        | empty => intro h; exact (Finset.not_nonempty_empty h).elim
        | cons a s ha ih =>
          intro _ hsub
          have haD : a ∈ D := hsub a (Finset.mem_cons_self a s)
          rcases s.eq_empty_or_nonempty with rfl | hsne
          · exact ⟨a, haD, fun d hd ↦ by
              rw [Finset.mem_singleton.mp hd]; exact specLE_refl a⟩
          · obtain ⟨m₀, hm₀D, hm₀⟩ := ih hsne (fun x hx ↦ hsub x (Finset.mem_cons_of_mem hx))
            obtain ⟨m, hmD, ham, hm₀m⟩ := hDdir a haD m₀ hm₀D
            refine ⟨m, hmD, fun d hd ↦ ?_⟩
            rcases Finset.mem_cons.mp hd with rfl | hds
            · exact ham
            · exact specLE_iff_forall_isOpen.mpr fun V hV h ↦
                specLE_iff_forall_isOpen.mp hm₀m V hV
                  (specLE_iff_forall_isOpen.mp (hm₀ d hds) V hV h)
      obtain ⟨m, hmD, hm⟩ := hex_fin hDfin.toFinset
        (by obtain ⟨x, hx⟩ := hDne; exact ⟨x, hDfin.mem_toFinset.mpr hx⟩)
        (fun x hx ↦ hDfin.mem_toFinset.mp hx)
      have hsm : SpecLE s m := hs.2 m (fun d hd ↦ hm d (hDfin.mem_toFinset.mpr hd))
      exact ⟨m, hmD, specLE_iff_forall_isOpen.mp hsm U hU hsU⟩
    · intro hU
      have : AlexandrovDiscrete X := inferInstance
      rw [isOpen_iff_forall_mem_open]
      intro x hx
      refine ⟨saturation ({x} : Set X), ?_, ?_, subset_saturation _ rfl⟩
      · intro y hy
        obtain ⟨z, hz, hzy⟩ := mem_saturation_iff.mp hy
        rw [mem_singleton_iff.mp hz] at hzy
        exact isSaturated_iff_forall_specLE.mp hU.1 x hx y hzy
      · have hsat :
            saturation ({x} : Set X) = ⋂ V : {V : Set X // IsOpen V ∧ x ∈ V}, V.val := by
          ext y
          simp only [mem_saturation_iff, mem_singleton_iff, exists_eq_left,
            specLE_iff_forall_isOpen, mem_iInter, Subtype.forall]
          exact ⟨fun h V hV ↦ h V hV.1 hV.2, fun h V hV hxV ↦ h V ⟨hV, hxV⟩⟩
        rw [hsat]
        exact isOpen_iInter_of_finite (fun V ↦ V.property.1)

/-! ## 4–5. `OpenExtension` is always sequentially compact and preserves `ContainsBetaNat` -/

/-- The open extension of any space is sequentially compact: every sequence converges to the
adjoined top point. -/
theorem openExtension_sequentiallyCompactSpace (X : Type*) [TopologicalSpace X] :
    SeqCompactSpace (OpenExtension X) := by
  refine ⟨fun u _ ↦ ⟨OpenExtension.point, mem_univ _, id, strictMono_id, ?_⟩⟩
  rw [tendsto_nhds]
  intro s hs hps
  have hs_univ : s = univ := (OpenExtension.isOpen_iff.mp hs).2 hps
  rw [hs_univ]
  exact Eventually.of_forall (fun _ ↦ trivial)

/-- If `X` contains a copy of `βℕ`, then so does its open extension `OpenExtension X`. -/
theorem openExtension_containsBetaNat {X : Type*} [TopologicalSpace X] (h : ContainsBetaNat X) :
    ContainsBetaNat (OpenExtension X) := by
  obtain ⟨f, hf⟩ := h.out
  exact ⟨OpenExtension.some ∘ f, OpenExtension.isOpenEmbedding_some.isEmbedding.comp hf⟩

/-! ## 6–8. Right order topology on `[0, 1] ∩ ℚ` -/

private theorem withUpper_isOpen_Ioi {α : Type*} [LinearOrder α] (a : Topology.WithUpper α) :
    IsOpen (Set.Ioi a) := by
  have : (Set.Ioi a) = (Set.Iic a)ᶜ := Set.compl_Iic.symm
  rw [this]
  exact isClosed_Iic.isOpen_compl

private theorem qUnit_specLE_iff (x y : Topology.WithUpper (Set.Icc (0 : ℚ) 1)) :
    SpecLE x y ↔ (Topology.WithUpper.ofUpper x : Set.Icc (0 : ℚ) 1) ≤
      Topology.WithUpper.ofUpper y := by
  have h1 : SpecLE x y ↔ y ⤳ x := by
    rw [specializes_iff_mem_closure]
    rfl
  rw [h1]
  exact Topology.IsUpper.specializes_iff

private theorem qUnit_saturation_singleton (b : Topology.WithUpper (Set.Icc (0 : ℚ) 1)) :
    saturation ({b} : Set (Topology.WithUpper (Set.Icc (0 : ℚ) 1))) = Set.Ici b := by
  ext y
  simp only [mem_saturation_iff, mem_singleton_iff, exists_eq_left, mem_Ici]
  exact qUnit_specLE_iff b y

/-- The right order topology on `[0, 1] ∩ ℚ` is a C-space. -/
theorem rightOrderRationalUnitInterval_cSpace :
    CSpace (Topology.WithUpper (Set.Icc (0 : ℚ) 1)) where
  exists_mem_interior_saturation U hU x hxU := by
    rcases Topology.IsUpper.exists_Ioi_subset_of_mem_nhds (hU.mem_nhds hxU) with ⟨a, hax, haU⟩ | rfl
    · let a' : ℚ := (Topology.WithUpper.ofUpper a).val
      let x' : ℚ := (Topology.WithUpper.ofUpper x).val
      have hax' : a' < x' := hax
      let b' : Set.Icc (0 : ℚ) 1 :=
        ⟨(a' + x') / 2, by constructor <;> linarith [(Topology.WithUpper.ofUpper a).property.1,
          (Topology.WithUpper.ofUpper x).property.2]⟩
      let b : Topology.WithUpper (Set.Icc (0 : ℚ) 1) := Topology.WithUpper.toUpper b'
      have hab : a < b := by change a' < (a' + x') / 2; linarith
      have hbx : b < x := by change (a' + x') / 2 < x'; linarith
      refine ⟨b, haU hab, ?_⟩
      rw [qUnit_saturation_singleton b]
      exact mem_interior.mpr ⟨Set.Ioi b, Set.Ioi_subset_Ici_self, withUpper_isOpen_Ioi b, hbx⟩
    · let z : Topology.WithUpper (Set.Icc (0 : ℚ) 1) :=
        Topology.WithUpper.toUpper ⟨0, le_rfl, zero_le_one⟩
      refine ⟨z, trivial, ?_⟩
      rw [qUnit_saturation_singleton z]
      have huniv : Set.Ici z = univ := eq_univ_of_forall fun y ↦
        (Topology.WithUpper.ofUpper y).property.1
      rw [huniv, interior_univ]
      trivial

/-- Every compact subset of `Topology.WithUpper α` for a linear order `α` is either empty or has a
least element. -/
private theorem withUpper_isCompact_exists_min {α : Type*} [LinearOrder α]
    {K : Set (Topology.WithUpper α)} (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ m ∈ K, ∀ y ∈ K, m ≤ y := by
  by_contra hno
  push Not at hno
  have hcov : K ⊆ ⋃ x : K, Set.Ioi x.val := by
    intro y hy
    obtain ⟨z, hzK, hzy⟩ := hno y hy
    exact mem_iUnion.mpr ⟨⟨z, hzK⟩, hzy⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K ↦ Set.Ioi x.val)
    (fun x ↦ withUpper_isOpen_Ioi x.val) hcov
  rcases t.eq_empty_or_nonempty with rfl | htne
  · obtain ⟨y, hy⟩ := hKne
    simpa using ht hy
  · obtain ⟨m, hm, hmin⟩ := t.exists_min_image (fun x : K ↦ x.val) htne
    have hm_cov := ht m.property
    simp only [mem_iUnion, mem_Ioi] at hm_cov
    obtain ⟨w, hw, hwm⟩ := hm_cov
    exact not_lt_of_ge (hmin w hw) hwm

/-- The right order topology on `[0, 1] ∩ ℚ` is coherent: every nonempty compact saturated set is
a closed ray `[m, 1]`, and the intersection of two closed rays is a closed ray, hence compact. -/
theorem rightOrderRationalUnitInterval_coherentSpace :
    CoherentSpace (Topology.WithUpper (Set.Icc (0 : ℚ) 1)) where
  isCompact_inter K₁ K₂ hK₁ hS₁ hK₂ hS₂ := by
    rcases (K₁ ∩ K₂).eq_empty_or_nonempty with h | ⟨z, hz₁, hz₂⟩
    · rw [h]; exact isCompact_empty
    · obtain ⟨m₁, hm₁, hle₁⟩ := withUpper_isCompact_exists_min hK₁ ⟨z, hz₁⟩
      obtain ⟨m₂, hm₂, hle₂⟩ := withUpper_isCompact_exists_min hK₂ ⟨z, hz₂⟩
      have hK₁_eq : K₁ = Set.Ici m₁ := by
        ext y
        exact ⟨fun hy ↦ hle₁ y hy, fun hy ↦
          isSaturated_iff_forall_specLE.mp hS₁ m₁ hm₁ y ((qUnit_specLE_iff m₁ y).mpr hy)⟩
      have hK₂_eq : K₂ = Set.Ici m₂ := by
        ext y
        exact ⟨fun hy ↦ hle₂ y hy, fun hy ↦
          isSaturated_iff_forall_specLE.mp hS₂ m₂ hm₂ y ((qUnit_specLE_iff m₂ y).mpr hy)⟩
      rw [hK₁_eq, hK₂_eq, Set.Ici_inter_Ici]
      exact Topology.IsUpper.isCompact_Ici (max m₁ m₂)

/-- The right order topology on `[0, 1] ∩ ℚ` does not have a basis of compact open sets: the only
compact open sets are `∅` and the whole space. -/
theorem rightOrderRationalUnitInterval_not_prespectralSpace :
    ¬ PrespectralSpace (Topology.WithUpper (Set.Icc (0 : ℚ) 1)) := by
  intro ⟨hbasis⟩
  let z0 : Topology.WithUpper (Set.Icc (0 : ℚ) 1) :=
    Topology.WithUpper.toUpper ⟨0, le_rfl, zero_le_one⟩
  let z1 : Topology.WithUpper (Set.Icc (0 : ℚ) 1) :=
    Topology.WithUpper.toUpper ⟨1, zero_le_one, le_rfl⟩
  have hz01 : z0 < z1 := by change (0 : ℚ) < 1; norm_num
  have hIoi_open : IsOpen (Set.Ioi z0) := withUpper_isOpen_Ioi z0
  obtain ⟨K, ⟨hKopen, hKcomp⟩, hz1K, hKsub⟩ := hbasis.exists_subset_of_mem_open hz01 hIoi_open
  obtain ⟨m, hmK, hmin⟩ := withUpper_isCompact_exists_min hKcomp ⟨z1, hz1K⟩
  have hm_pos : z0 < m := hKsub hmK
  rcases Topology.IsUpper.exists_Ioi_subset_of_mem_nhds (hKopen.mem_nhds hmK) with
    ⟨a, ham, haK⟩ | hKuniv
  · let a' : ℚ := (Topology.WithUpper.ofUpper a).val
    let m' : ℚ := (Topology.WithUpper.ofUpper m).val
    have ham' : a' < m' := ham
    let mid : Topology.WithUpper (Set.Icc (0 : ℚ) 1) := Topology.WithUpper.toUpper
      ⟨(a' + m') / 2, by constructor <;> linarith [(Topology.WithUpper.ofUpper a).property.1,
        (Topology.WithUpper.ofUpper m).property.2]⟩
    have ha_mid : a < mid := by change a' < (a' + m') / 2; linarith
    have hmid_m : mid < m := by change (a' + m') / 2 < m'; linarith
    exact not_lt_of_ge (hmin mid (haK ha_mid)) hmid_m
  · have : z0 ∈ Set.Ioi z0 := hKsub (hKuniv.symm ▸ mem_univ z0)
    exact lt_irrefl z0 this

end TopologyByExample
