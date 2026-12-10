/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.NoetherianSpace
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffProperties
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupProperties
public import LeanPool.TopologyByExample.Theorems.Indiscrete
public import LeanPool.TopologyByExample.Theorems.PolishSpacesProperties

/-!
# Sharpenings and Counterexamples from Open-Problem Triage Batch 6

This module formalizes eight knock-out results surfaced in Batch 6:

1. `compact_punctiform_totallyDisconnected`: every compact punctiform space is totally disconnected
   (dropping `T2Space`).
2. `indiscrete_noetherianSpace`: every indiscrete space is Noetherian (knocking out
   `noetherian, second-countable => countable` without `T0Space` via `indiscrete-reals`).
3. `stronglyConnected_fSpace`: every strongly connected space is an F-space (every cozero set is
   empty or `univ`, knocking out `f-space, t2 => ~has-nontrivial-convergent-sequence` without
   `completely-regular`).
4. `embeddableInRealLine_secondCountable`: every space embeddable in `ℝ` is second countable
   (knocking out `linearly-orderable, separable => embeddable-in-real-line` without `connected`
   via `double-arrow`).
5. `indiscrete_stronglyTwoHomogeneous` and `indiscrete_stronglyLocallyHomogeneous`: every
   indiscrete space is strongly 2-homogeneous and strongly locally homogeneous (knocking out four
   `t0` sharpness candidates via `indiscrete-pair`).
6. `cdh_rigid_separable_subsingleton`: every separable, rigid, countable dense homogeneous space
   has at most one point (dropping `T1Space`).
7. `homogeneous_not_weaklyLocallyCompact_nowhereLocallyCompact`: every homogeneous space that is
   not weakly locally compact is nowhere locally compact (without `T2Space`).

This file was written by Antigravity (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

/-! ## 1. Compact punctiform spaces are totally disconnected (without `T2Space`) -/

/-- Every compact punctiform space is totally disconnected (without assuming `T2Space`). -/
theorem compact_punctiform_totallyDisconnected {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [PunctiformSpace X] : TotallyDisconnectedSpace X where
  isTotallyDisconnected_univ _ _ hs :=
    (PunctiformSpace.out (closure _) isClosed_closure.isCompact hs.closure).anti subset_closure

/-! ## 2. Every indiscrete space is Noetherian -/

/-- Every indiscrete topological space is Noetherian: it has at most two open sets. -/
theorem indiscrete_noetherianSpace {X : Type*} [TopologicalSpace X] [IndiscreteTopology X] :
    NoetherianSpace X := by
  have hfin : Finite (Opens X) := by
    refine Finite.of_injective (fun U : Opens X ↦ decide ((U : Set X) = univ)) ?_
    intro U V h
    have hiff : (U : Set X) = univ ↔ (V : Set X) = univ := by
      simpa using congrArg (· = true) h
    rcases _root_.IndiscreteTopology.isOpen_iff (U : Set X) |>.mp U.isOpen with hU | hU <;>
      rcases _root_.IndiscreteTopology.isOpen_iff (V : Set X) |>.mp V.isOpen with hV | hV
    · exact Opens.ext (hU.trans hV.symm)
    · have : (U : Set X) = univ := hiff.mpr hV
      exact Opens.ext (this.trans hV.symm)
    · have : (V : Set X) = univ := hiff.mp hU
      exact Opens.ext (hU.trans this.symm)
    · exact Opens.ext (hU.trans hV.symm)
  exact ⟨(Finite.wellFounded_of_trans_of_irrefl _).apply⟩

/-! ## 3. Every strongly connected space is an F-space -/

/-- Every strongly connected space is an F-space: every continuous real-valued function is
constant, so every cozero set is either empty or the whole space. -/
theorem stronglyConnected_fSpace {X : Type*} [TopologicalSpace X] [StronglyConnectedSpace X] :
    FSpace X where
  out f g hdisj := by
    have hcl : ∀ h : C(X, ℝ), IsClosed {x : X | h x ≠ 0} := fun h ↦ by
      rcases isEmpty_or_nonempty X with hE | hNE
      · have : {x : X | h x ≠ 0} = ∅ := eq_empty_of_isEmpty _
        rw [this]; exact isClosed_empty
      · obtain ⟨x₀⟩ := hNE
        by_cases h0 : h x₀ = 0
        · have : {x : X | h x ≠ 0} = ∅ := by
            ext x; simp [StronglyConnectedSpace.apply_eq_apply h x x₀, h0]
          rw [this]; exact isClosed_empty
        · have : {x : X | h x ≠ 0} = univ := by
            ext x; simp [StronglyConnectedSpace.apply_eq_apply h x x₀, h0]
          rw [this]; exact isClosed_univ
    rwa [(hcl f).closure_eq, (hcl g).closure_eq]

/-! ## 4. Spaces embeddable in `ℝ` are second countable -/

/-- Every space embeddable in the real line is second countable. -/
theorem embeddableInRealLine_secondCountable {X : Type*} [TopologicalSpace X]
    [EmbeddableInRealLine X] : SecondCountableTopology X := by
  obtain ⟨f, hf⟩ := EmbeddableInRealLine.out (X := X)
  exact hf.isInducing.secondCountableTopology

/-! ## 5. Indiscrete spaces are strongly 2-homogeneous and strongly locally homogeneous -/

private def indiscreteHomeomorph {X : Type*} [t : TopologicalSpace X] [IndiscreteTopology X]
    (e : X ≃ X) : X ≃ₜ X where
  toEquiv := e
  continuous_toFun := by
    have htop : t = ⊤ := _root_.IndiscreteTopology.eq_top (α := X)
    subst htop; exact continuous_top
  continuous_invFun := by
    have htop : t = ⊤ := _root_.IndiscreteTopology.eq_top (α := X)
    subst htop; exact continuous_top

/-- Every indiscrete space is strongly 2-homogeneous: every bijection is an autohomeomorphism. -/
theorem indiscrete_stronglyTwoHomogeneous {X : Type*} [TopologicalSpace X] [IndiscreteTopology X] :
    StronglyTwoHomogeneousSpace X where
  out x₁ x₂ y₁ y₂ hx hy := by
    classical
    let e₁ : X ≃ X := Equiv.swap x₁ y₁
    let z : X := e₁ x₂
    have hzy₁ : z ≠ y₁ := fun h ↦ hx (e₁.injective (by simpa [e₁, z] using h.symm))
    let e₂ : X ≃ X := Equiv.swap z y₂
    let e : X ≃ X := e₁.trans e₂
    refine ⟨indiscreteHomeomorph e, ?_, ?_⟩
    · change e₂ (e₁ x₁) = y₁
      have : e₁ x₁ = y₁ := Equiv.swap_apply_left x₁ y₁
      rw [this]
      exact Equiv.swap_apply_of_ne_of_ne hzy₁.symm hy
    · change e₂ (e₁ x₂) = y₂
      exact Equiv.swap_apply_left z y₂

/-- Every indiscrete space is strongly locally homogeneous. -/
theorem indiscrete_stronglyLocallyHomogeneous {X : Type*} [TopologicalSpace X]
    [IndiscreteTopology X] : StronglyLocallyHomogeneousSpace X where
  out x W hWo hxW := by
    classical
    have hWuniv : W = univ := by
      rcases (_root_.IndiscreteTopology.isOpen_iff W).mp hWo with rfl | h
      · exact hxW.elim
      · exact h
    refine ⟨univ, isOpen_univ, trivial, hWuniv ▸ Subset.rfl, fun a _ b _ ↦ ?_⟩
    exact ⟨indiscreteHomeomorph (Equiv.swap a b), Equiv.swap_apply_left a b,
      fun _ hz ↦ (hz trivial).elim⟩

/-! ## 6. Separable rigid CDH spaces are subsingletons (without `T1Space`) -/

/-- Every separable, rigid, countable dense homogeneous space has at most one point (without
assuming `T1Space`). -/
theorem cdh_rigid_separable_subsingleton {X : Type*} [TopologicalSpace X]
    [CountableDenseHomogeneousSpace X] [RigidSpace X] [SeparableSpace X] : Subsingleton X := by
  classical
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense X
  have hDuniv : D = univ := by
    ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out D (insert x D) hDc hDd
      (hDc.insert x) (hDd.mono (subset_insert x D))
    rw [RigidSpace.out h, Homeomorph.refl_apply, image_id] at hh
    rw [hh]
    exact mem_insert x D
  have hdisc : DiscreteTopology X := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    by_contra hnotopen
    have hdense : Dense ({x}ᶜ : Set X) := by
      rw [dense_iff_inter_open]
      intro U hUo ⟨y, hyU⟩
      by_cases hyx : y = x
      · subst hyx
        by_contra hnone
        push Not at hnone
        have hUeq : U = {y} := by
          ext z
          exact ⟨fun hz ↦ by_contra fun hzy ↦
                   Set.eq_empty_iff_forall_notMem.mp hnone z ⟨hz, hzy⟩,
                 fun hz ↦ by rw [mem_singleton_iff.mp hz]; exact hyU⟩
        exact hnotopen (hUeq ▸ hUo)
      · exact ⟨y, hyU, hyx⟩
    have hcnt : ({x}ᶜ : Set X).Countable :=
      (hDuniv ▸ hDc).mono (subset_univ _)
    obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out univ ({x}ᶜ)
      (hDuniv ▸ hDc) dense_univ hcnt hdense
    simp only [RigidSpace.out h, Homeomorph.refl_apply, image_id] at hh
    have : x ∈ ({x}ᶜ : Set X) := hh ▸ mem_univ x
    exact this rfl
  refine ⟨fun x y ↦ ?_⟩
  let h : X ≃ₜ X :=
    { toEquiv := Equiv.swap x y
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  have hEq : h x = x := congrArg (fun f : X ≃ₜ X ↦ f x) (RigidSpace.out h)
  simpa [h] using hEq.symm

/-! ## 7. Homogeneous non-weakly-locally-compact spaces are nowhere locally compact -/

/-- Every homogeneous space that is not weakly locally compact is nowhere locally compact
(without assuming `T2Space`). -/
theorem homogeneous_not_weaklyLocallyCompact_nowhereLocallyCompact {X : Type*}
    [TopologicalSpace X] [HomogeneousSpace X] (hnw : ¬ WeaklyLocallyCompactSpace X) :
    NowhereLocallyCompactSpace X where
  out K hK := by
    by_contra hne
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
    apply hnw
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨h, hx⟩ := HomogeneousSpace.out x₀ x
    refine ⟨h '' K, hK.image h.continuous, mem_nhds_iff.mpr ?_⟩
    refine ⟨h '' interior K, image_mono interior_subset,
      h.isOpenMap _ isOpen_interior, ⟨x₀, hx₀, hx⟩⟩

end TopologyByExample
