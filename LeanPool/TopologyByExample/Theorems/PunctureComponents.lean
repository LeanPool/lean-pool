/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.TwoPiecePunctures

/-!
# Detecting complementary components on dense unions

An increasing dense union detects any three distinct components of a puncture.
Embeddings transport the bound of at most two components.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.DendriteTheory

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subset meets at most two components of a puncture. -/
def TraceAtMostTwo (c : X) (S : Set X) : Prop :=
  ∀ x y z : ({c}ᶜ : Set X), x.val ∈ S → y.val ∈ S → z.val ∈ S →
    ConnectedComponents.mk x = ConnectedComponents.mk y ∨
      ConnectedComponents.mk x = ConnectedComponents.mk z ∨
      ConnectedComponents.mk y = ConnectedComponents.mk z

/-- A connected set avoiding the puncture has a one-component trace. -/
theorem traceAtMostTwo_of_preconnected {c : X} {S : Set X}
    (hS : IsPreconnected S) (hc : c ∉ S) : TraceAtMostTwo c S := by
  intro x y z hx hy _
  exact Or.inl (subsingleton_componentTrace c hS hc ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)

/-- An embedded punctured space with at most two components has the same trace bound. -/
theorem AtMostTwoPunctureComponents.trace_image {q : X} (hq : AtMostTwoPunctureComponents q)
    (f : C(X, Y)) (hf : Function.Injective f) : TraceAtMostTwo (f q) (range f) := by
  let g : ({q}ᶜ : Set X) → ({f q}ᶜ : Set Y) := fun x ↦
    ⟨f x.val, fun he ↦ x.property (hf (mem_singleton_iff.mp he))⟩
  have hg : Continuous g := (f.continuous.comp continuous_subtype_val).subtype_mk _
  intro x y z hx hy hz
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  obtain ⟨w, hw⟩ := hz
  have huq : u ≠ q := fun he ↦ x.property (hu.symm.trans (congrArg f he))
  have hvq : v ≠ q := fun he ↦ y.property (hv.symm.trans (congrArg f he))
  have hwq : w ≠ q := fun he ↦ z.property (hw.symm.trans (congrArg f he))
  have hgu : g ⟨u, huq⟩ = x := Subtype.ext hu
  have hgv : g ⟨v, hvq⟩ = y := Subtype.ext hv
  have hgw : g ⟨w, hwq⟩ = z := Subtype.ext hw
  have h := hq (ConnectedComponents.mk ⟨u, huq⟩) (ConnectedComponents.mk ⟨v, hvq⟩)
    (ConnectedComponents.mk ⟨w, hwq⟩)
  have hm := h.imp (congrArg hg.connectedComponentsMap)
    (Or.imp (congrArg hg.connectedComponentsMap) (congrArg hg.connectedComponentsMap))
  simpa only [Continuous.connectedComponentsMap_mk, hgu, hgv, hgw] using hm

/-- A puncture with the two-component property has finitely many components. -/
theorem AtMostTwoPunctureComponents.finite {c : X} (hc : AtMostTwoPunctureComponents c) :
    Finite (ConnectedComponents ({c}ᶜ : Set X)) := by
  classical
  let A := ConnectedComponents ({c}ᶜ : Set X)
  by_cases hpair : ∃ x y : A, x ≠ y
  · obtain ⟨x, y, hxy⟩ := hpair
    apply finite_univ_iff.mp
    apply ((finite_singleton y).insert x).subset
    intro z _
    rcases hc x y z with he | he | he
    · exact False.elim (hxy he)
    · exact Or.inl he.symm
    · exact Or.inr (mem_singleton_iff.mpr he.symm)
  · let : Subsingleton A := ⟨fun x y ↦ by
      by_contra hxy
      exact hpair ⟨x, y, hxy⟩⟩
    infer_instance

variable [T1Space X] [LocallyConnectedSpace X]

/-- An increasing dense union detects any three distinct complementary components. -/
theorem atMostTwo_of_dense_union (c : X) (K : ℕ → Set X) (hK : Monotone K)
    (hd : Dense (⋃ n, K n)) (htrace : ∀ n, TraceAtMostTwo c (K n)) :
    AtMostTwoPunctureComponents c := by
  have hmeet (x : ({c}ᶜ : Set X)) : ∃ n, ∃ y : ({c}ᶜ : Set X),
      y.val ∈ K n ∧ ConnectedComponents.mk y = ConnectedComponents.mk x := by
    let C := connectedComponentIn ({c}ᶜ : Set X) x.val
    obtain ⟨y, hyK, hyC⟩ := hd.exists_mem_open
      (show IsOpen C from isClosed_singleton.isOpen_compl.connectedComponentIn)
      ⟨x.val, mem_connectedComponentIn x.property⟩
    obtain ⟨n, hyn⟩ := mem_iUnion.mp hyK
    change y ∈ connectedComponentIn ({c}ᶜ : Set X) x.val at hyC
    rw [connectedComponentIn_eq_image x.property] at hyC
    obtain ⟨y, hy, rfl⟩ := hyC
    exact ⟨n, y, hyn, ConnectedComponents.coe_eq_coe'.mpr hy⟩
  intro a b d
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe d
  obtain ⟨i, u, hu, hux⟩ := hmeet x
  obtain ⟨j, v, hv, hvy⟩ := hmeet y
  obtain ⟨k, w, hw, hwz⟩ := hmeet z
  have h := htrace (max i (max j k)) u v w
    (hK (le_max_left _ _) hu)
    (hK ((le_max_left j k).trans (le_max_right i (max j k))) hv)
    (hK ((le_max_right j k).trans (le_max_right i (max j k))) hw)
  simpa only [hux, hvy, hwz] using h

end TopologyByExample.DendriteTheory
