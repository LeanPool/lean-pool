/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Complex.Cardinality
public import LeanPool.TopologyByExample.Theorems.ChartCardinality
public import LeanPool.TopologyByExample.Theorems.WithTopology

/-!
# Cardinalities of real lines and planes with different topologies

Changing the topology on the reals or adjoining finitely many points preserves their
cardinality. The real plane has the same cardinality as the real line.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Cardinal

namespace TopologyByExample.RealCardinalities

/-- The real numbers with any specified topology have continuum cardinality. -/
theorem withTopology_real {t : TopologicalSpace ℝ} : CardinalityContinuum (WithTopology ℝ t) :=
  (mk_congr (WithTopology.equiv _ _)).trans mk_real

/-- Adjoining a single point preserves continuum cardinality. -/
theorem option {X : Type*} (h : CardinalityContinuum X) : CardinalityContinuum (Option X) := by
  change #(Option X) = 𝔠
  rw [mk_option, show #X = 𝔠 from h]
  exact continuum_add_nat 1

/-- Adjoining two points preserves continuum cardinality. -/
theorem sum_bool {X : Type} (h : CardinalityContinuum X) : CardinalityContinuum (X ⊕ Bool) := by
  change #(X ⊕ Bool) = 𝔠
  rw [mk_sum, lift_id, lift_id, mk_bool, show #X = 𝔠 from h]
  exact continuum_add_ofNat

/-- The Cartesian plane has continuum cardinality. -/
theorem real_plane : CardinalityContinuum (ℝ × ℝ) := by
  change #(ℝ × ℝ) = 𝔠
  rw [mk_prod, lift_id, mk_real, continuum_mul_self]

end TopologyByExample.RealCardinalities
