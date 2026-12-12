/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.Katetov
public import Mathlib.Topology.Sequences

/-!
# Katětov's obstruction with a nondiscrete Fréchet–Urysohn factor

A nondiscrete Fréchet–Urysohn space has a sequence converging to a point that is
different from every term. Katětov's product theorem therefore applies whenever
one factor is not perfectly normal and the other is nondiscrete, Fréchet–Urysohn
and T₁. First countability gives an immediate specialization.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology

namespace TopologyByExample

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- A nondiscrete Fréchet–Urysohn space has a convergent sequence none of whose terms
equals its limit. -/
theorem exists_tendsto_ne_of_not_discreteTopology [FrechetUrysohnSpace Y]
    (hY : ¬DiscreteTopology Y) :
    ∃ (y : ℕ → Y) (y₀ : Y), Tendsto y atTop (𝓝 y₀) ∧ ∀ n, y n ≠ y₀ := by
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Y, ¬IsOpen ({y₀} : Set Y) := by
    simpa only [discreteTopology_iff_isOpen_singleton, not_forall] using hY
  have hclosure : y₀ ∈ closure ({y₀}ᶜ : Set Y) := by
    rw [mem_closure_iff_nhdsWithin_neBot, neBot_iff]
    exact mt (isOpen_singleton_iff_punctured_nhds y₀).mpr hy₀
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.mp hclosure
  exact ⟨y, y₀, hlim, fun n ↦ hy n⟩

/-- A product is not completely normal if its first factor is not perfectly normal
and its second factor is a nondiscrete Fréchet–Urysohn T₁ space. -/
theorem not_completelyNormalSpace_prod_of_frechetUrysohn [T1Space Y]
    [FrechetUrysohnSpace Y] (hX : ¬PerfectlyNormalSpace X) (hY : ¬DiscreteTopology Y) :
    ¬CompletelyNormalSpace (X × Y) := by
  obtain ⟨y, y₀, hlim, hne⟩ := exists_tendsto_ne_of_not_discreteTopology hY
  exact not_completelyNormalSpace_prod hX hlim hne

/-- A product is not completely normal if its second factor is not perfectly normal
and its first factor is a nondiscrete Fréchet–Urysohn T₁ space. -/
theorem not_completelyNormalSpace_prod_of_frechetUrysohn_left [T1Space X]
    [FrechetUrysohnSpace X] (hY : ¬PerfectlyNormalSpace Y) (hX : ¬DiscreteTopology X) :
    ¬CompletelyNormalSpace (X × Y) := by
  intro h
  have : CompletelyNormalSpace (Y × X) :=
    (Homeomorph.prodComm Y X).isInducing.completelyNormalSpace
  exact not_completelyNormalSpace_prod_of_frechetUrysohn hY hX inferInstance

/-- A product is not completely normal if its first factor is not perfectly normal
and its second factor is a nondiscrete first-countable T₁ space. -/
theorem not_completelyNormalSpace_prod_of_firstCountable [T1Space Y]
    [FirstCountableTopology Y] (hX : ¬PerfectlyNormalSpace X) (hY : ¬DiscreteTopology Y) :
    ¬CompletelyNormalSpace (X × Y) :=
  not_completelyNormalSpace_prod_of_frechetUrysohn hX hY

/-- A product is not completely normal if its second factor is not perfectly normal
and its first factor is a nondiscrete first-countable T₁ space. -/
theorem not_completelyNormalSpace_prod_of_firstCountable_left [T1Space X]
    [FirstCountableTopology X] (hY : ¬PerfectlyNormalSpace Y) (hX : ¬DiscreteTopology X) :
    ¬CompletelyNormalSpace (X × Y) :=
  not_completelyNormalSpace_prod_of_frechetUrysohn_left hY hX

end TopologyByExample
