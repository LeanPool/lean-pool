/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.HomeomorphContinuousMap
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.WellFoundedSet
public import Mathlib.SetTheory.Cardinal.Finsupp
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Order.OrderClosed
public import LeanPool.TopologyByExample.Operators.OpenExtension
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Theorems.CountableDispersionSet
public import LeanPool.TopologyByExample.Theorems.DomainTheoryFrontierTheorems
public import LeanPool.TopologyByExample.Theorems.DomainTheoryOperatorTransfers
public import LeanPool.TopologyByExample.Theorems.HasClosedPoint
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupCore
public import LeanPool.TopologyByExample.Theorems.PolishSpacesProperties

/-!
# Sharpenings and Counterexamples from Open-Problem Triage Batch 2

This module records nine results surfaced during open-problem candidate triage:

1. `countable_sober_locallyCompact_coherent_secondCountable`: every countable, sober, locally
   compact, coherent space is second countable (dropping compactness via `OpenExtension`).
2. `prespectralSpace_of_countable_of_locallyCompact_of_sober` in
   `DomainTheoryFrontierTheorems` gives a compact open basis under countability, sobriety and
   local compactness.
3. `discrete_nonempty_admitsTopologicalGroupStructure`: every nonempty discrete space admits a
   topological group structure (dropping countability).
4. `indiscrete_nonempty_admitsTopologicalGroupStructure`: every nonempty indiscrete space admits
   a topological group structure (showing `AdmitsTopologicalGroupStructure` does not imply `T2`
   without `T0`).
5. `indiscrete_nontrivial_not_hasClosedPoint`: no nontrivial indiscrete space has a closed point
   (showing `CompactSpace` + `Nonempty` does not imply `HasClosedPoint` without `T0`).
6. `discrete_linearlyOrderable`: every discrete space is linearly orderable (dropping countability).
7. `finiteHomeomorphismGroup_compactOpenHomeoGroup`: every space with a finite homeomorphism group
   has a topological homeomorphism group in the compact-open topology (dropping `T1Space`).
8. `finite_compactOpenHomeoGroup`: every finite space has a topological homeomorphism group in the
   compact-open topology (dropping `T0Space`, corollary of `7`).
9. `leftRay_not_hasCountableDispersionSet`: the left ray topology on `ω₁` is scattered yet has no
   countable dispersion set.

This file was written by Antigravity (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace
open scoped Cardinal

universe u

namespace TopologyByExample

/-! ## 1. Dropping compactness from the second-countability theorem via `OpenExtension` -/

/-- Every countable, sober, locally compact, coherent space is second countable. -/
theorem countable_sober_locallyCompact_coherent_secondCountable
    {X : Type*} [TopologicalSpace X] [Countable X] [SoberSpace X]
    [LocallyCompactSpace X] [CoherentSpace X] : SecondCountableTopology X := by
  have : Countable (OpenExtension X) := OpenExtension.countable_iff.mpr inferInstance
  have : SoberSpace (OpenExtension X) := OpenExtension.soberSpace_iff.mpr inferInstance
  have : LocallyCompactSpace (OpenExtension X) :=
    OpenExtension.locallyCompactSpace_iff.mpr inferInstance
  have : CoherentSpace (OpenExtension X) := OpenExtension.coherentSpace_iff.mpr inferInstance
  have : SecondCountableTopology (OpenExtension X) :=
    secondCountableTopology_of_countable_of_stablyCompact
  exact OpenExtension.secondCountableTopology_iff.mp inferInstance

/-! ## 3–4. Every nonempty set admits a group structure (discrete & indiscrete) -/

private theorem nonempty_exists_group (X : Type u) [Nonempty X] : Nonempty (Group X) := by
  by_cases hfin : Finite X
  · have : Fintype X := Fintype.ofFinite X
    have : NeZero (Fintype.card X) := ⟨Fintype.card_pos.ne'⟩
    let e : X ≃ Multiplicative (ULift.{u} (ZMod (Fintype.card X))) :=
      (((Fintype.equivFin X).trans (ZMod.finEquiv (Fintype.card X)).toEquiv).trans
        Equiv.ulift.symm).trans Multiplicative.ofAdd
    exact ⟨e.group⟩
  · have : Infinite X := not_finite_iff_infinite.mp hfin
    have hcard : #(X →₀ ULift.{u} (ZMod 2)) = #X := by
      have h1 : #(X →₀ ULift.{u} (ZMod 2)) = max #X #(ULift.{u} (ZMod 2)) :=
        Cardinal.mk_finsupp_of_infinite X (ULift.{u} (ZMod 2))
      have h2 : #(ULift.{u} (ZMod 2)) ≤ #X :=
        Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk X)
      rw [h1, max_eq_left h2]
    obtain ⟨e₀⟩ := Cardinal.eq.mp hcard.symm
    let e : X ≃ Multiplicative (X →₀ ULift.{u} (ZMod 2)) := e₀.trans Multiplicative.ofAdd
    exact ⟨e.group⟩

/-- Every nonempty discrete space admits a topological group structure. -/
theorem discrete_nonempty_admitsTopologicalGroupStructure
    {X : Type*} [TopologicalSpace X] [DiscreteTopology X] [Nonempty X] :
    AdmitsTopologicalGroupStructure X := by
  obtain ⟨g⟩ := nonempty_exists_group X
  let _ : Group X := g
  exact ⟨g, { continuous_mul := continuous_of_discreteTopology
              continuous_inv := continuous_of_discreteTopology }⟩

/-- Every nonempty indiscrete space admits a topological group structure. -/
theorem indiscrete_nonempty_admitsTopologicalGroupStructure
    {X : Type*} [t : TopologicalSpace X] [IndiscreteTopology X] [Nonempty X] :
    AdmitsTopologicalGroupStructure X := by
  obtain ⟨g⟩ := nonempty_exists_group X
  let _ : Group X := g
  have htop : t = ⊤ := _root_.IndiscreteTopology.eq_top (α := X)
  exact ⟨g, { continuous_mul := by subst htop; exact continuous_top
              continuous_inv := by subst htop; exact continuous_top }⟩

/-! ## 5. Nontrivial indiscrete spaces have no closed point -/

/-- No nontrivial indiscrete space has a closed point. -/
theorem indiscrete_nontrivial_not_hasClosedPoint
    {X : Type*} [TopologicalSpace X] [IndiscreteTopology X] [Nontrivial X] :
    ¬ HasClosedPoint X := by
  intro ⟨x, hx⟩
  obtain ⟨y, hy⟩ := exists_ne x
  rcases (_root_.IndiscreteTopology.isOpen_iff ({x} : Set X)ᶜ).mp hx.isOpen_compl with h | h
  · have : y ∈ ({x} : Set X)ᶜ := hy
    rw [h] at this
    exact this
  · have : x ∈ ({x} : Set X)ᶜ := by rw [h]; trivial
    exact this rfl

/-! ## 6. Every discrete space is linearly orderable -/

private theorem prodLex_uLiftInt_discrete {α : Type u} [LinearOrder α] :
    @DiscreteTopology (α ×ₗ ULift.{u} ℤ) (Preorder.topology (α ×ₗ ULift.{u} ℤ)) := by
  let _ : LinearOrder (ULift.{u} ℤ) := LinearOrder.lift' ULift.down ULift.down_injective
  let _ : TopologicalSpace (α ×ₗ ULift.{u} ℤ) := Preorder.topology (α ×ₗ ULift.{u} ℤ)
  have : OrderTopology (α ×ₗ ULift.{u} ℤ) := ⟨rfl⟩
  rw [discreteTopology_iff_isOpen_singleton]
  intro p
  let a : α := (ofLex p).1
  let k : ℤ := (ofLex p).2.down
  have hp : p = toLex (a, ULift.up k) := by
    have : ofLex p = (a, ULift.up k) := Prod.ext rfl rfl
    rw [← this, toLex_ofLex]
  have hIoo : Set.Ioo (toLex (a, ULift.up (k - 1))) (toLex (a, ULift.up (k + 1))) = {p} := by
    ext q
    simp only [Set.mem_Ioo, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have hq : q = toLex ((ofLex q).1, ULift.up (ofLex q).2.down) := by
        have : ofLex q = ((ofLex q).1, ULift.up (ofLex q).2.down) := Prod.ext rfl rfl
        rw [← this, toLex_ofLex]
      rw [hq] at h1 h2 ⊢
      rw [hp]
      rw [Prod.Lex.lt_iff] at h1 h2
      have hlt_ulift : ∀ m₁ m₂ : ℤ, ULift.up.{u} m₁ < ULift.up.{u} m₂ ↔ m₁ < m₂ :=
        fun _ _ ↦ Iff.rfl
      simp only [ofLex_toLex, hlt_ulift] at h1 h2
      rcases h1 with hab | ⟨hab, hkm⟩
      · rcases h2 with hba | ⟨hba, _⟩
        · exact absurd (hab.trans hba) (lt_irrefl a)
        · exact absurd (hba ▸ hab) (lt_irrefl a)
      · rcases h2 with hba | ⟨_, hmk⟩
        · exact absurd (hab ▸ hba) (lt_irrefl a)
        · have hmk' : (ofLex q).2.down = k := by omega
          rw [← hab, hmk']
    · rintro rfl
      rw [hp, Prod.Lex.lt_iff, Prod.Lex.lt_iff]
      have hlt_ulift : ∀ m₁ m₂ : ℤ, ULift.up.{u} m₁ < ULift.up.{u} m₂ ↔ m₁ < m₂ :=
        fun _ _ ↦ Iff.rfl
      simp only [ofLex_toLex, hlt_ulift]
      exact ⟨Or.inr ⟨trivial, by omega⟩, Or.inr ⟨trivial, by omega⟩⟩
  rw [← hIoo]
  exact isOpen_Ioo

private theorem discrete_order_of_equiv_lex_int {X α : Type u} [LinearOrder α]
    (e : X ≃ (α ×ₗ ULift.{u} ℤ)) :
    ∃ o : LinearOrder X, @Preorder.topology X o.toPreorder = ⊥ := by
  let _ : LinearOrder (ULift.{u} ℤ) := LinearOrder.lift' ULift.down ULift.down_injective
  let o : LinearOrder X := LinearOrder.lift' e e.injective
  refine ⟨o, ?_⟩
  let _ : LinearOrder X := o
  let _ : TopologicalSpace X := Preorder.topology X
  have : OrderTopology X := ⟨rfl⟩
  let _ : TopologicalSpace (α ×ₗ ULift.{u} ℤ) := Preorder.topology (α ×ₗ ULift.{u} ℤ)
  have : OrderTopology (α ×ₗ ULift.{u} ℤ) := ⟨rfl⟩
  have hdiscY : DiscreteTopology (α ×ₗ ULift.{u} ℤ) := prodLex_uLiftInt_discrete
  let eIso : X ≃o (α ×ₗ ULift.{u} ℤ) :=
    { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hcont : Continuous e := eIso.toHomeomorph.continuous
  have hdiscX : DiscreteTopology X := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hpre : e ⁻¹' {e x} = {x} := by
      ext y; simp [e.injective.eq_iff]
    rw [← hpre]
    exact (isOpen_discrete {e x}).preimage hcont
  exact hdiscX.eq_bot

private theorem infinite_discrete_order_exists (X : Type u) [LinearOrder X] [Infinite X] :
    ∃ o : LinearOrder X, @Preorder.topology X o.toPreorder = ⊥ := by
  let _ : LinearOrder (ULift.{u} ℤ) := LinearOrder.lift' ULift.down ULift.down_injective
  have hcard : #(X ×ₗ ULift.{u} ℤ) = #X := by
    change #(X × ULift.{u} ℤ) = #X
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift, Cardinal.mk_int,
      Cardinal.lift_aleph0]
    exact Cardinal.mul_eq_left (Cardinal.aleph0_le_mk X) (Cardinal.aleph0_le_mk X)
      Cardinal.aleph0_ne_zero
  obtain ⟨e⟩ := Cardinal.eq.mp hcard.symm
  exact discrete_order_of_equiv_lex_int e

/-- Every discrete topological space is linearly orderable (without assuming countability). -/
theorem discrete_linearlyOrderable {X : Type u} [t : TopologicalSpace X] [DiscreteTopology X] :
    ∃ o : LinearOrder X, @OrderTopology X t o.toPreorder := by
  classical
  have htbot : t = ⊥ := DiscreteTopology.eq_bot
  by_cases hfin : Finite X
  · have : Fintype X := Fintype.ofFinite X
    let e := Fintype.equivFin X
    let o : LinearOrder X := LinearOrder.lift' e e.injective
    refine ⟨o, ?_⟩
    have hbot : @Preorder.topology X o.toPreorder = ⊥ := by
      let _ : LinearOrder X := o
      let _ : TopologicalSpace X := @Preorder.topology X o.toPreorder
      have : OrderTopology X := ⟨rfl⟩
      have : DiscreteTopology X := Finite.instDiscreteTopology
      exact DiscreteTopology.eq_bot
    exact @OrderTopology.mk X t o.toPreorder (htbot.trans hbot.symm)
  · have : Infinite X := not_finite_iff_infinite.mp hfin
    let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
    obtain ⟨o, hbot⟩ := infinite_discrete_order_exists X
    exact ⟨o, @OrderTopology.mk X t o.toPreorder (htbot.trans hbot.symm)⟩

/-! ## 7–8. Every space with a finite homeomorphism group (in particular every finite space) has a
compact-open topological homeomorphism group -/

/-- Every topological space with a finite homeomorphism group has a topological homeomorphism group
in the compact-open topology, without assuming `T1Space` or `T0Space`. -/
theorem finiteHomeomorphismGroup_compactOpenHomeoGroup {X : Type*} [TopologicalSpace X]
    [FiniteHomeomorphismGroup X] : CompactOpenHomeoGroup X := by
  let _ : TopologicalSpace (X ≃ₜ X) := compactOpenHomeoTopology X
  have hfin : Finite (X ≃ₜ X) := FiniteHomeomorphismGroup.out
  have : Fintype (X ≃ₜ X) := Fintype.ofFinite (X ≃ₜ X)
  have hRight : ∀ b : X ≃ₜ X, Continuous (fun f : X ≃ₜ X ↦ f.trans b) := fun b ↦ by
    rw [continuous_induced_rng]
    change Continuous ((fun f : C(X, X) ↦ b.asContinuousMap.comp f) ∘ Homeomorph.asContinuousMap)
    exact (ContinuousMap.continuous_postcomp (X := X) b.asContinuousMap).comp continuous_induced_dom
  have hLeft : ∀ a : X ≃ₜ X, Continuous (fun g : X ≃ₜ X ↦ a.trans g) := fun a ↦ by
    rw [continuous_induced_rng]
    change Continuous ((fun g : C(X, X) ↦ g.comp a.asContinuousMap) ∘ Homeomorph.asContinuousMap)
    exact (ContinuousMap.continuous_precomp (Z := X) a.asContinuousMap).comp continuous_induced_dom
  let U (a : X ≃ₜ X) : Set (X ≃ₜ X) := ⋂ V : {V : Set (X ≃ₜ X) // IsOpen V ∧ a ∈ V}, V.val
  have hUopen : ∀ a, IsOpen (U a) := fun a ↦ isOpen_iInter_of_finite (fun V ↦ V.property.1)
  have hUmem : ∀ a, a ∈ U a := fun a ↦ mem_iInter.mpr (fun V ↦ V.property.2)
  have hUsub : ∀ a W, IsOpen W → a ∈ W → U a ⊆ W := fun a W hW ha ↦
    iInter_subset (fun V : {V : Set (X ≃ₜ X) // IsOpen V ∧ a ∈ V} ↦ V.val) ⟨W, hW, ha⟩
  have hcomp : Continuous (fun p : (X ≃ₜ X) × (X ≃ₜ X) ↦ p.1.trans p.2) := by
    rw [continuous_def]
    intro W hW
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨a, b⟩ hab
    refine ⟨U a ×ˢ U b, ?_, (hUopen a).prod (hUopen b), hUmem a, hUmem b⟩
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hxb : x.trans b ∈ W :=
      hUsub a ((fun f : X ≃ₜ X ↦ f.trans b) ⁻¹' W) (hW.preimage (hRight b)) hab hx
    exact hUsub b ((fun g : X ≃ₜ X ↦ x.trans g) ⁻¹' W) (hW.preimage (hLeft x)) hxb hy
  let n : ℕ := Fintype.card (X ≃ₜ X)
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨Homeomorph.refl X⟩
  have hpow_cont : ∀ k : ℕ, Continuous (fun f : X ≃ₜ X ↦ f ^ k) := by
    intro k
    induction k with
    | zero => exact continuous_const
    | succ k ih =>
      have heq : (fun f : X ≃ₜ X ↦ f ^ (k + 1)) =
          (fun p : (X ≃ₜ X) × (X ≃ₜ X) ↦ p.1.trans p.2) ∘ fun f ↦ (f ^ k, f) := by
        funext f
        rw [pow_succ']
        rfl
      rw [heq]
      exact hcomp.comp (ih.prodMk continuous_id)
  have hsymm_eq : (fun f : X ≃ₜ X ↦ f.symm) = fun f : X ≃ₜ X ↦ f ^ (n - 1) := by
    funext f
    have hcard : f ^ n = 1 := pow_card_eq_one (x := f)
    have hmul : f * f ^ (n - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hn, hcard]
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  exact ⟨hcomp, hsymm_eq ▸ hpow_cont (n - 1)⟩

/-- Every finite topological space has a topological homeomorphism group in the compact-open
topology, without assuming `T0Space`. -/
theorem finite_compactOpenHomeoGroup {X : Type*} [TopologicalSpace X] [Finite X] :
    CompactOpenHomeoGroup X := by
  have : FiniteHomeomorphismGroup X :=
    ⟨Finite.of_injective Homeomorph.toEquiv (fun _ _ h ↦ Homeomorph.ext (Equiv.congr_fun h))⟩
  exact finiteHomeomorphismGroup_compactOpenHomeoGroup

/-! ## 8. Left ray topology on `ω₁` has no countable dispersion set -/

/-- The left ray topology on `ω₁` has no countable dispersion set: deleting any countable subset
leaves an uncountable lower-set subspace in which any two nonempty open sets intersect. -/
theorem leftRay_not_hasCountableDispersionSet :
    ¬ HasCountableDispersionSet LeftRay := by
  intro ⟨D, hDc, hDt⟩
  obtain ⟨b, hb⟩ := LeftRay.bddAbove_of_countable hDc
  obtain ⟨x, hbx⟩ := exists_gt b
  obtain ⟨y, hxy⟩ := exists_gt x
  have hxD : x ∈ Dᶜ := fun h ↦ not_lt_of_ge (hb h) hbx
  have hyD : y ∈ Dᶜ := fun h ↦ not_lt_of_ge (hb h) (hbx.trans hxy)
  have hpre : IsPreconnected (Dᶜ : Set LeftRay) := by
    intro U V hUo hVo _ ⟨u, huD, huU⟩ ⟨v, hvD, hvV⟩
    rcases LeftRay.isOpen_iff.mp hUo with rfl | ⟨a₁, rfl⟩
    · exact ⟨v, hvD, trivial, hvV⟩
    · rcases LeftRay.isOpen_iff.mp hVo with rfl | ⟨a₂, rfl⟩
      · exact ⟨u, huD, huU, trivial⟩
      · rcases le_total a₁ a₂ with h12 | h21
        · exact ⟨u, huD, huU, lt_of_lt_of_le huU h12⟩
        · exact ⟨v, hvD, lt_of_lt_of_le hvV h21, hvV⟩
  have hsubsing := hDt Dᶜ Subset.rfl hpre
  exact hxy.ne (hsubsing hxD hyD)

end TopologyByExample
