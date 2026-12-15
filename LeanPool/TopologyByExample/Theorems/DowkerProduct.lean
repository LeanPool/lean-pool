/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.UnitInterval
public import LeanPool.TopologyByExample.Theorems.Dowker

/-!
# Normal products and countable paracompactness

The closed-sequence criterion detects failure of normality after taking a product
with a space containing a nontrivial convergent sequence. The converse for compact
metrizable factors is developed alongside this implication.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology

namespace TopologyByExample

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Closed sets placed at the points of any sequence form a closed subset
of the product when their first-coordinate sets decrease to the empty set. -/
theorem isClosed_iUnion_prod_singleton_of_antitone [T1Space Y]
    {F : ℕ → Set X} (hFc : ∀ n, IsClosed (F n)) (hFa : Antitone F)
    (hF : ⋂ n, F n = ∅) (y : ℕ → Y) : IsClosed (⋃ n, F n ×ˢ {y n}) := by
  have hlf : LocallyFinite (fun n ↦ F n ×ˢ {y n}) := by
    intro x
    obtain ⟨N, hN⟩ : ∃ N, x.1 ∉ F N := by
      by_contra! h
      exact (eq_empty_iff_forall_notMem.1 hF) x.1 (mem_iInter.2 h)
    refine ⟨Prod.fst ⁻¹' (F N)ᶜ,
      ((hFc N).isOpen_compl.preimage continuous_fst).mem_nhds hN,
      (finite_le_nat N).subset fun n hn ↦ ?_⟩
    change n ≤ N
    by_contra hlt
    obtain ⟨z, hz, hzN⟩ := hn
    exact hzN (hFa (le_of_lt (lt_of_not_ge hlt)) hz.1)
  exact hlf.isClosed_iUnion fun n ↦ (hFc n).prod isClosed_singleton

/-- If a factor contains a sequence converging to a point outside its range,
normality of the product forces countable paracompactness of the other factor. -/
theorem countablyParacompactSpace_of_normalSpace_prod_of_tendsto [T1Space Y]
    [NormalSpace (X × Y)] {y : ℕ → Y} {z : Y} (hy : ∀ n, y n ≠ z)
    (hz : Tendsto y atTop (𝓝 z)) : CountablyParacompactSpace X := by
  apply countablyParacompactSpace_of_exists_open_iInter_closure_eq_empty
  intro F hFc hFa hF
  let A : Set (X × Y) := ⋃ n, F n ×ˢ {y n}
  let B : Set (X × Y) := Prod.snd ⁻¹' {z}
  have hA : IsClosed A := isClosed_iUnion_prod_singleton_of_antitone hFc hFa hF y
  have hB : IsClosed B := isClosed_singleton.preimage continuous_snd
  have hAB : A ⊆ Bᶜ := by
    intro p hpA hpB
    obtain ⟨n, hn⟩ := mem_iUnion.1 hpA
    exact hy n ((mem_singleton_iff.1 hn.2).symm.trans hpB)
  obtain ⟨U, hUo, hAU, hUB⟩ := normal_exists_closure_subset hA hB.isOpen_compl hAB
  refine ⟨fun n ↦ (fun x : X ↦ (x, y n)) ⁻¹' U,
    fun n ↦ hUo.preimage (continuous_id.prodMk continuous_const), ?_, ?_⟩
  · intro n x hx
    exact hAU (mem_iUnion.2 ⟨n, hx, rfl⟩)
  · refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    have hxy : ∀ n, (x, y n) ∈ closure U := fun n ↦
      (continuous_id.prodMk continuous_const).closure_preimage_subset U (mem_iInter.1 hx n)
    have hxz : (x, z) ∈ closure U := isClosed_closure.mem_of_tendsto
      (tendsto_const_nhds.prodMk_nhds hz) (Eventually.of_forall hxy)
    exact hUB hxz rfl

end TopologyByExample
