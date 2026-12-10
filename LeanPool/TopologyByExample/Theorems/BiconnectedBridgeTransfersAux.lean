/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.DiscreteSubset

/-!
# Interpolation at closed discrete attachment points

A real function continuous on a closed set extends while taking prescribed compatible
values on a closed discrete set of attachment points.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology

namespace TopologyByExample.BiconnectedBridgeTree

/-- Extend prescribed values on a closed discrete set and a compatible continuous function
on a closed set. -/
theorem exists_extension_on_ports {Y : Type*} [TopologicalSpace Y] [NormalSpace Y]
    (ports closed : Set Y) (hports : ∀ t ⊆ ports, IsClosed t) (hclosed : IsClosed closed)
    (a b : Y → ℝ) (hb : ContinuousOn b closed) (hab : EqOn a b (ports ∩ closed)) :
    ∃ g : C(Y, ℝ), EqOn g a ports ∧ EqOn g b closed := by
  classical
  let f := ports.piecewise a b
  have hfa : EqOn f a ports := piecewise_eqOn _ _ _
  have hfb : EqOn f b closed := by
    intro y hy
    by_cases hp : y ∈ ports
    · exact (hfa hp).trans (hab ⟨hp, hy⟩)
    · simp [f, hp]
  have hd : IsDiscrete ports := isDiscrete_iff_forall_mem_exists_isClosed.mpr
    fun t ht ↦ ⟨t, hports t ht, inter_eq_left.mpr ht⟩
  have : DiscreteTopology ports := isDiscrete_iff_discreteTopology.mp hd
  have hcont : ContinuousOn f (ports ∪ closed) :=
    (continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology).union_of_isClosed
      (hb.congr hfb) (hports _ Subset.rfl) hclosed
  let v : C(↥(ports ∪ closed), ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hcont⟩
  obtain ⟨g, hg⟩ := v.exists_restrict_eq ((hports _ Subset.rfl).union hclosed)
  have hgf : EqOn g f (ports ∪ closed) := fun x hx ↦
    DFunLike.congr_fun hg ⟨x, hx⟩
  exact ⟨g, (hgf.mono subset_union_left).trans hfa,
    (hgf.mono subset_union_right).trans hfb⟩

end TopologyByExample.BiconnectedBridgeTree
