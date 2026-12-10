/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.SigmaLocallyFiniteNormal
public import LeanPool.TopologyByExample.Theorems.LocallyFiniteMap
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.Metrizable.Basic

/-!
# Nagata–Smirnov metrization: sufficiency

A regular space with a sigma-locally finite basis maps into a countable product
of uniform function spaces. For each pair of basis layers, Urysohn functions
separate the closed inner cores from the complements of outer basis members.
Local finiteness makes each uniform-function coordinate continuous, and the
closed cores recover every neighbourhood. The resulting inducing map yields a
compatible pseudometric; the T0 hypothesis makes the space metrizable.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Metric
open scoped BoundedContinuousFunction

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X] [RegularSpace X] [SigmaLocallyFiniteBase X]

/-- A regular space with a sigma-locally finite basis is pseudometrizable. -/
theorem pseudoMetrizableSpace_of_sigmaLocallyFiniteBase : PseudoMetrizableSpace X := by
  classical
  let := normalSpace_of_sigmaLocallyFiniteBase (X := X)
  obtain ⟨B, hB, hBf⟩ := SigmaLocallyFiniteBase.exists_basis (X := X)
  let Core (m : ℕ) (U : Set X) := closure (SigmaLocallyFiniteBase.innerUnion B m U)
  have hCore m U : Core m U ⊆ U :=
    SigmaLocallyFiniteBase.closure_innerUnion_subset B hBf m U
  have hex (k : ℕ × ℕ) (U : B k.1) : ∃ f : C(X, ℝ),
      (∀ x, x ∉ U.val → f x = 0) ∧
      (∀ x, x ∈ Core k.2 U.val → f x = 1) ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨f, hzero, hone, hbound⟩ := exists_continuous_zero_one_of_isClosed
      (hB.isOpen (mem_iUnion.2 ⟨k.1, U.property⟩)).isClosed_compl
      (isClosed_closure (s := SigmaLocallyFiniteBase.innerUnion B k.2 U.val))
      (disjoint_left.2 fun _ hx hc ↦ hx (hCore k.2 U.val hc))
    exact ⟨f, hzero, hone, hbound⟩
  choose f hfzero hfone hfbound using hex
  let (n : ℕ) : TopologicalSpace (B n) := ⊥
  let (n : ℕ) : DiscreteTopology (B n) := ⟨rfl⟩
  let Y := ∀ k : ℕ × ℕ, B k.1 →ᵇ ℝ
  let F : X → Y := fun x k ↦ boundedFamilyMap (f k) (hfbound k) x
  have hF : Continuous F := continuous_pi fun k ↦
    continuous_boundedFamilyMap (f k) (hfbound k) Subtype.val (hBf k.1) (hfzero k)
  have hFind : IsInducing F := by
    apply isInducing_iff_nhds.2
    intro x
    apply le_antisymm (hF.continuousAt.le_comap)
    apply hB.nhds_hasBasis.ge_iff.2
    rintro U ⟨hU, hxU⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 hU
    obtain ⟨V, hV, hxV, hVU⟩ := hB.exists_closure_subset (hB.mem_nhds hU hxU)
    obtain ⟨m, hm⟩ := mem_iUnion.1 hV
    let u : B n := ⟨U, hn⟩
    have hxCore : x ∈ Core m U := subset_closure
      (mem_iUnion.2 ⟨⟨⟨V, hm⟩, hVU⟩, hxV⟩)
    have hxOne : F x (n, m) u = 1 := hfone (n, m) u x hxCore
    have hev : Continuous (fun y : Y ↦ y (n, m) u) :=
      (BoundedContinuousFunction.lipschitz_eval_const u).continuous.comp
        (continuous_apply (n, m))
    have hnh : {y : Y | 0 < y (n, m) u} ∈ 𝓝 (F x) :=
      (isOpen_lt continuous_const hev).mem_nhds (by
        change 0 < F x (n, m) u
        rw [hxOne]
        exact zero_lt_one)
    apply Filter.mem_of_superset (Filter.preimage_mem_comap hnh)
    intro y hy
    change 0 < f (n, m) u y at hy
    by_contra hyU
    rw [hfzero (n, m) u y hyU] at hy
    exact lt_irrefl _ hy
  exact hFind.pseudoMetrizableSpace

/-- Nagata–Smirnov sufficiency: a regular T0 space with a sigma-locally finite
basis is metrizable. -/
theorem metrizableSpace_of_sigmaLocallyFiniteBase [T0Space X] : MetrizableSpace X := by
  let := pseudoMetrizableSpace_of_sigmaLocallyFiniteBase (X := X)
  infer_instance

end TopologyByExample
