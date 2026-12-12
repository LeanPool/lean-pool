/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.NestedInterval
public import LeanPool.TopologyByExample.Theorems.ChartCardinality

/-!
# The continuum-sized nested interval space

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

public section

open Set Cardinal
namespace TopologyByExample.NestedIntervalContinuum

/-- The product model with real-sized indiscrete blocks. -/
abbrev Space := Topology.WithUpper ℕᵒᵈ × WithTopology ℝ ⊤

/-- Replacing the indiscrete interval by an indiscrete real line does not change its topology. -/
noncomputable def indiscreteIntervalHomeomorph :
    WithTopology (Ioo (0 : ℝ) 1) ⊤ ≃ₜ WithTopology ℝ ⊤ where
  toEquiv := (WithTopology.equiv _ ⊤).trans
    ((Cardinal.eq.mp ((mk_Ioo_real (by norm_num)).trans mk_real.symm)).some.trans
      (WithTopology.equiv _ ⊤).symm)
  continuous_toFun := continuous_of_indiscreteTopology
  continuous_invFun := continuous_of_indiscreteTopology

/-- The classical nested interval topology is homeomorphic to the real-block product model. -/
noncomputable def intervalHomeomorph :
    WithTopology (Ioo (0 : ℝ) 1) nestedIntervalTopology ≃ₜ Space :=
  nonempty_homeomorph_nestedIntervalTopology.some.trans
    ((Homeomorph.refl _).prodCongr indiscreteIntervalHomeomorph)

/-- The nested interval space has cardinality continuum. -/
theorem cardinality_continuum : CardinalityContinuum Space := by
  unfold CardinalityContinuum
  rw [← mk_congr intervalHomeomorph.toEquiv, mk_congr (WithTopology.equiv _ _)]
  exact mk_Ioo_real (by norm_num)

/-- The classical nested interval space is uncountable. -/
theorem not_countable : ¬ Countable Space := by
  intro h
  have hc := mk_le_aleph0 (α := Space)
  rw [show #Space = 𝔠 from cardinality_continuum] at hc
  exact (not_le_of_gt aleph0_lt_continuum) hc

end TopologyByExample.NestedIntervalContinuum
