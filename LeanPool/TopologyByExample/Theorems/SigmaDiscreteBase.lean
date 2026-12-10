/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.Developments
public import LeanPool.TopologyByExample.Theorems.SigmaLocallyFiniteBase
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Sigma-discrete bases from collectionwise normal developments

The discrete open refinements of development covers form a basis. Pairing their
two natural indices yields a sigma-discrete basis. Metric balls supply a
development, so every metrizable space has such a basis.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace Metric

namespace TopologyByExample

/-- A topological basis which is a countable union of discrete families. -/
class SigmaDiscreteBase (X : Type*) [TopologicalSpace X] : Prop where
  /-- The discrete basis layers, with discreteness measured in the ambient space. -/
  exists_basis : ∃ B : ℕ → Set (Set X), IsTopologicalBasis (⋃ n, B n) ∧
    ∀ n, IsDiscreteFamily (fun b : B n ↦ b.val)

variable {X : Type*} [TopologicalSpace X]

/-- Discrete families are locally finite, so a sigma-discrete basis is sigma-locally finite. -/
instance (priority := 100) sigmaLocallyFiniteBase_of_sigmaDiscreteBase [SigmaDiscreteBase X] :
    SigmaLocallyFiniteBase X := by
  obtain ⟨B, hB, hBd⟩ := SigmaDiscreteBase.exists_basis (X := X)
  exact ⟨⟨B, hB, fun n ↦ (hBd n).locallyFinite⟩⟩

/-- A collectionwise-normal space with a development has a sigma-discrete basis. -/
theorem sigmaDiscreteBase_of_development [CollectionwiseNormalSpace X] (D : Development X) :
    SigmaDiscreteBase X := by
  classical
  have hex (m : ℕ) := D.exists_discrete_open_refinement
    (fun U : D.cover m ↦ U.val) (fun U ↦ D.isOpen m U U.property)
    (fun x ↦ by obtain ⟨U, hU, hxU⟩ := D.exists_mem m x; exact ⟨⟨U, hU⟩, hxU⟩)
  choose V hVo hVd hVU hVc using hex
  let B (k : ℕ) := range (V (Nat.unpair k).1 (Nat.unpair k).2)
  refine ⟨⟨B, ?_, fun k ↦ (hVd (Nat.unpair k).1 (Nat.unpair k).2).on_range⟩⟩
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro W hW
    obtain ⟨k, U, rfl⟩ := mem_iUnion.1 hW
    exact hVo (Nat.unpair k).1 (Nat.unpair k).2 U
  · intro x U hxU hUo
    obtain ⟨m, hm⟩ := D.refines x U hUo hxU
    obtain ⟨n, W, hxW⟩ := mem_iUnion₂.1 (hVc m ▸ mem_univ x)
    refine ⟨V m n W, ?_, hxW, ?_⟩
    · apply mem_iUnion.2
      refine ⟨Nat.pair m n, ?_⟩
      change V m n W ∈ range (V (Nat.unpair (Nat.pair m n)).1
        (Nat.unpair (Nat.pair m n)).2)
      rw [Nat.unpair_pair]
      exact mem_range_self W
    · exact (hVU m n W).trans (hm W W.property (hVU m n W hxW))

section Metric

variable (X : Type*) [PseudoMetricSpace X]

/-- Balls of radius tending to zero form a development in any pseudometric space. -/
def metricDevelopment : Development X where
  cover n := range (fun x : X ↦ ball x (1 / ((n : ℝ) + 1)))
  isOpen _ _ h := by obtain ⟨x, rfl⟩ := h; exact isOpen_ball
  sUnion_eq n := by
    rw [sUnion_range, iUnion_eq_univ_iff]
    exact fun x ↦ ⟨x, mem_ball_self (by positivity)⟩
  refines x U hU hx := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨n, ?_⟩
    rintro _ ⟨y, rfl⟩ hxy z hzy
    apply hball
    have hx' := mem_ball.1 hxy
    have hz' := mem_ball.1 hzy
    have ht := dist_triangle z y x
    rw [dist_comm y x] at ht
    apply mem_ball.2
    linarith

end Metric

/-- Every metrizable space has a sigma-discrete basis. -/
theorem sigmaDiscreteBase_of_metrizableSpace [MetrizableSpace X] : SigmaDiscreteBase X := by
  let := TopologicalSpace.metrizableSpaceMetric X
  let := collectionwiseNormalSpace_of_paracompactSpace (X := X)
  exact sigmaDiscreteBase_of_development (metricDevelopment X)

end TopologyByExample
