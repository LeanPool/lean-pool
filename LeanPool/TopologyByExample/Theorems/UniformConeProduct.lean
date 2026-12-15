/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.UniformConePaths
public import LeanPool.TopologyByExample.Theorems.PseudocompactProduct

/-!
# The uniform cone as a continuous image of a cylinder

Collapsing the zero-height face is continuous for the uniform cone topology.
With a nonempty base it is surjective, giving pseudocompactness from the compact
factor theorem without identifying the topology with a quotient topology.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TopologyByExample.UniformCone

variable {X : Type*} [TopologicalSpace X]

/-- Collapse the cylinder's zero-height face to the apex. -/
def collapse (p : X × unitInterval) : UniformCone X := radial p.1 p.2

/-- Cylinder collapse is continuous even when the base is not compact. -/
theorem continuous_collapse : Continuous (collapse : X × unitInterval → UniformCone X) := by
  have hpositive : ContinuousOn (collapse : X × unitInterval → UniformCone X)
      {p | 0 < p.2.val} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hx : Continuous (fun p : {p : X × unitInterval | 0 < p.2.val} ↦ p.val.1) :=
      continuous_fst.comp continuous_subtype_val
    have ht : Continuous (fun p : {p : X × unitInterval | 0 < p.2.val} ↦
        (⟨p.val.2.val, p.property, p.val.2.property.2⟩ : ConeHeight)) :=
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _
    convert continuous_of.comp (hx.prodMk ht) using 1
    · funext p
      exact dite_eq_left p.property
  rw [continuous_iff_continuousAt]
  intro p
  have hheight : Continuous (fun p : X × unitInterval ↦ p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  by_cases hp : 0 < p.2.val
  · exact (hpositive p hp).continuousAt ((isOpen_lt continuous_const hheight).mem_nhds hp)
  · have ht : p.2 = 0 := Subtype.ext (le_antisymm (not_lt.mp hp) p.2.property.1)
    have hc : collapse p = apex := by simp only [collapse, ht, radial_zero]
    rw [continuousAt_def, hc]
    intro U hU
    obtain ⟨ε, hε, hstrip⟩ := exists_strip_subset hU
    apply mem_of_superset ((isOpen_lt hheight continuous_const).mem_nhds
      (show p.2.val < ε by rw [ht]; exact hε))
    intro q hq
    apply hstrip
    simpa only [mem_ofPred_eq, collapse, height_radial] using hq

omit [TopologicalSpace X] in
/-- Every point of a cone over a nonempty space is represented in the cylinder. -/
theorem surjective_collapse [Nonempty X] :
    Function.Surjective (collapse : X × unitInterval → UniformCone X) := by
  intro z
  cases z with
  | none => exact ⟨(Classical.arbitrary X, 0), radial_zero _⟩
  | some p =>
    refine ⟨(p.1, ⟨p.2.val, p.2.property.1.le, p.2.property.2⟩), ?_⟩
    simp only [collapse, radial, dite_eq_left p.2.property.1]
    rfl

/-- Pseudocompactness passes from a nonempty base to its uniform-height cone. -/
theorem pseudocompactSpace [Nonempty X] [PseudocompactSpace X] :
    PseudocompactSpace (UniformCone X) := by
  let : PseudocompactSpace (X × unitInterval) := PseudocompactSpace.prod_of_compactSpace
  exact PseudocompactSpace.of_surjective continuous_collapse surjective_collapse

end TopologyByExample.UniformCone
