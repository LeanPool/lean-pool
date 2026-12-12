/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.InterlockingInterval
public import LeanPool.TopologyByExample.Spaces.PrimeIdealTopology
public import LeanPool.TopologyByExample.Theorems.RightOrderTopologies
public import LeanPool.TopologyByExample.Operators.OpenExtension
public import LeanPool.TopologyByExample.Operators.ClosedExtension
public import Mathlib.Analysis.Real.Cardinality

/-!
# Countability of further spaces

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

public section

open Set Cardinal
namespace TopologyByExample.CardinalitySpaceCoverage

/-- The Cantor space is uncountable. -/
theorem cantor_not_countable : ¬ Countable (ℕ → Bool) := by
  intro h
  have hc := mk_le_aleph0 (α := ℕ → Bool)
  rw [← power_def, mk_bool, mk_nat, two_power_aleph0] at hc
  exact (not_le_of_gt aleph0_lt_continuum) hc

/-- The prime spectrum of the integers is countable. -/
theorem primeIdeal_countable : Countable (PrimeSpectrum ℤ) := by
  have h : Function.Injective (fun I : Ideal ℤ => Submodule.IsPrincipal.generator I) := by
    intro I J hij
    change Submodule.IsPrincipal.generator I = Submodule.IsPrincipal.generator J at hij
    rw [← Ideal.span_singleton_generator I, ← Ideal.span_singleton_generator J, hij]
  let : Countable (Ideal ℤ) := h.countable
  exact (show Function.Injective (fun p : PrimeSpectrum ℤ => p.asIdeal) from
    fun _ _ h => PrimeSpectrum.ext h).countable

/-- The interlocking interval space is uncountable. -/
theorem interlocking_not_countable : ¬ Countable InterlockingInterval := by
  intro h
  let f : Ioo (0 : ℝ) 1 → InterlockingInterval :=
    fun x => InterlockingInterval.mk x 0 (by simpa using x.property.1)
      (by simpa using x.property.2)
  have hf : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext (congrArg InterlockingInterval.toReal hxy)
  let : Countable (Ioo (0 : ℝ) 1) := hf.countable
  have hc := mk_le_aleph0 (α := Ioo (0 : ℝ) 1)
  rw [mk_Ioo_real (by norm_num)] at hc
  exact (not_le_of_gt aleph0_lt_continuum) hc

/-- The right order topology on the reals has an uncountable underlying set. -/
theorem rightOrderReals_not_countable : ¬ Countable (Topology.WithUpper ℝ) := by
  change ¬ Countable ℝ
  exact not_countable (α := ℝ)

/-- The chosen bounded right order example has countably many points. -/
theorem rightOrderBounded_countable : Countable (Topology.WithUpper (WithTop ℕ)) := by
  change Countable (WithTop ℕ)
  infer_instance

/-- The open extension of the indiscrete pair is countable. -/
theorem openExtensionPair_countable : Countable (OpenExtension (WithTopology Bool ⊤)) := by
  let : Countable (WithTopology Bool ⊤) :=
    (WithTopology.equiv Bool ⊤).injective.countable
  infer_instance

/-- The closed extension of the indiscrete pair is countable. -/
theorem closedExtensionPair_countable : Countable (ClosedExtension (WithTopology Bool ⊤)) := by
  let : Countable (WithTopology Bool ⊤) :=
    (WithTopology.equiv Bool ⊤).injective.countable
  infer_instance

end TopologyByExample.CardinalitySpaceCoverage
