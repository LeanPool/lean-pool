/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.CutParameter
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-! # First nominal cuts of the occurrence coding

Properness and continuity of the clock ensure that
the infimum is an actual first hit, including at levels with pauses.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.Strict.Roads

theorem clock_surjective (p : ParametrizedWalk) : Function.Surjective p.val.2 :=
  p.val.2.continuous.surjective p.property.2.2.2.1 p.property.2.2.1

theorem cutSet_nonempty (p : ParametrizedWalk) (t : ℝ) :
    {u : ℝ | t ≤ p.val.2 u}.Nonempty := by
  obtain ⟨u, hu⟩ := clock_surjective p t
  exact ⟨u, hu.ge⟩

theorem cutSet_bddBelow (p : ParametrizedWalk) (t : ℝ) :
    BddBelow {u : ℝ | t ≤ p.val.2 u} := by
  obtain ⟨v, hv⟩ := clock_surjective p (t - 1)
  refine ⟨v, fun u hu => ?_⟩
  by_contra hn
  have hh := p.property.2.1 (le_of_lt (lt_of_not_ge hn))
  rw [hv] at hh
  change t ≤ p.val.2 u at hu
  linarith only [hu, hh]

theorem clock_cutParameter (p : ParametrizedWalk) (t : ℝ) :
    p.val.2 (cutParameter p t) = t := by
  have he : p.val.2 '' {u : ℝ | t ≤ p.val.2 u} = Ici t := by
    change p.val.2 '' (p.val.2 ⁻¹' Ici t) = Ici t
    exact (clock_surjective p).image_preimage _
  rw [cutParameter, p.property.2.1.map_csInf_of_continuousAt p.val.2.continuous.continuousAt
    (cutSet_nonempty p t) (cutSet_bddBelow p t), he, csInf_Ici]

theorem cutParameter_le_iff (p : ParametrizedWalk) (t u : ℝ) :
    cutParameter p t ≤ u ↔ t ≤ p.val.2 u := by
  constructor
  · intro hu
    rw [← clock_cutParameter p t]
    exact p.property.2.1 hu
  · exact fun hu => csInf_le (cutSet_bddBelow p t) hu

theorem monotone_cutParameter (p : ParametrizedWalk) : Monotone (cutParameter p) := by
  intro a b hab
  apply (cutParameter_le_iff p a _).2
  rw [clock_cutParameter]
  exact hab

theorem cutParameter_translate {p q : ParametrizedWalk} (k i : ℝ)
    (hc : ∀ u : ℝ, p.val.2 (u + k) = q.val.2 u + i) (t : ℝ) :
    cutParameter p (t + i) = cutParameter q t + k := by
  have hle : cutParameter p (t + i) ≤ cutParameter q t + k := by
    apply (cutParameter_le_iff p _ _).2
    rw [hc, clock_cutParameter]
  have hge : cutParameter q t ≤ cutParameter p (t + i) - k := by
    apply (cutParameter_le_iff q _ _).2
    have hh := hc (cutParameter p (t + i) - k)
    rw [sub_add_cancel, clock_cutParameter] at hh
    linarith only [hh]
  linarith only [hle, hge]

end AhlbergHoffman.Strict.Roads
