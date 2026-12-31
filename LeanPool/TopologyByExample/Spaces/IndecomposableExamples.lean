/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.BucketHandleArcs
public import LeanPool.TopologyByExample.Spaces.DyadicSolenoidArcs
public import LeanPool.TopologyByExample.Theorems.Composants
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Arcs and connectedness obstructions in the two inverse-limit examples

Explicit compatible coordinate maps embed an interval into each continuum.
The generic composant theory supplies the failures of local and path
connectedness, without mistaking either example for an arcless continuum.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set
open TopologyByExample.SequentialInverseLimit

namespace TopologyByExample.BucketHandle

/-- Dividing a point of the unit interval by a power of two stays in the unit interval. -/
theorem div_two_pow_mem_unitInterval (n : ℕ) (x : unitInterval) :
    (x : ℝ) / (2 : ℝ) ^ n ∈ unitInterval := by
  constructor
  · exact div_nonneg x.property.1 (by positivity)
  · apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mpr
    simpa only [one_mul] using x.property.2.trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

/-- Dividing by a power of two is a continuous self-map of the unit interval. -/
theorem continuous_div_two_pow (n : ℕ) : Continuous fun x : unitInterval ↦
    (⟨(x : ℝ) / (2 : ℝ) ^ n, div_two_pow_mem_unitInterval n x⟩ : unitInterval) := by
  fun_prop

/-- Coordinates of a visible arc in the tent-map inverse limit. -/
def arcCoordinate (n : ℕ) : C(unitInterval, unitInterval) where
  toFun x := ⟨(x : ℝ) / (2 : ℝ) ^ n, div_two_pow_mem_unitInterval n x⟩
  continuous_toFun := continuous_div_two_pow n

/-- The halving coordinates obey the tent-map equations. -/
theorem bonding_arcCoordinate (n : ℕ) (x : unitInterval) :
    tent (arcCoordinate (n + 1) x) = arcCoordinate n x := by
  have hhalf : (arcCoordinate (n + 1) x : ℝ) ≤ 1 / 2 := by
    change (x : ℝ) / (2 : ℝ) ^ (n + 1) ≤ 1 / 2
    apply (div_le_iff₀ (by positivity)).mpr
    rw [pow_succ]
    have hpow := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)
    have hx := x.property.2
    nlinarith
  apply Subtype.ext
  rw [tent_of_le_half _ hhalf]
  change 2 * ((x : ℝ) / (2 : ℝ) ^ (n + 1)) = (x : ℝ) / (2 : ℝ) ^ n
  rw [pow_succ]
  ring

/-- The compatible coordinates define an interval map into the bucket-handle. -/
def arcMap : C(unitInterval, Space) :=
  lift (X := fun _ ↦ unitInterval) (fun _ ↦ tent) arcCoordinate bonding_arcCoordinate

/-- The zeroth coordinate makes this interval map injective. -/
theorem injective_arcMap : Function.Injective arcMap := by
  intro x y he
  apply Subtype.ext
  have h := congrArg (fun z : Space ↦ (z.val 0 : ℝ)) he
  simpa [arcMap, lift, arcCoordinate] using h

/-- The bucket-handle contains a nonconstant path. -/
theorem not_totallyPathDisconnectedSpace : ¬TotallyPathDisconnectedSpace Space := by
  intro h
  let p : Path (arcMap 0) (arcMap 1) :=
    { toFun := arcMap, continuous_toFun := arcMap.continuous, source' := rfl, target' := rfl }
  exact zero_ne_one (injective_arcMap (h.eq_of_joined _ _ ⟨p⟩))

/-- The bucket-handle is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace Space :=
  indecomposable.not_locallyConnectedSpace

/-- The bucket-handle is not path connected. -/
theorem not_pathPreconnectedSpace : ¬PathPreconnectedSpace Space :=
  indecomposable.not_pathPreconnectedSpace

/-- The bucket-handle is not biconnected. -/
theorem not_biconnected : ¬BiconnectedSpace Space := by
  let := TopologicalSpace.metrizableSpaceMetric Space
  exact not_biconnected_of_compact_metric

end TopologyByExample.BucketHandle

namespace TopologyByExample.DyadicSolenoid

/-- Coordinates of a one-parameter arc in the solenoid. -/
def arcCoordinate (n : ℕ) : C(unitInterval, Circle) where
  toFun x := Circle.exp ((x : ℝ) / (2 : ℝ) ^ n)
  continuous_toFun := by fun_prop

/-- The exponential coordinates obey the squaring equations. -/
theorem bonding_arcCoordinate (n : ℕ) (x : unitInterval) :
    square (arcCoordinate (n + 1) x) = arcCoordinate n x := by
  change Circle.exp ((x : ℝ) / (2 : ℝ) ^ (n + 1)) ^ 2 =
    Circle.exp ((x : ℝ) / (2 : ℝ) ^ n)
  rw [← Circle.exp_natCast_mul]
  congr 1
  rw [pow_succ]
  ring

/-- The compatible exponential coordinates give an interval map into the solenoid. -/
def arcMap : C(unitInterval, Space) :=
  lift (X := fun _ ↦ Circle) (fun _ ↦ square) arcCoordinate bonding_arcCoordinate

/-- The zeroth coordinate is injective on this short interval of angles. -/
theorem injective_arcMap : Function.Injective arcMap := by
  intro x y he
  apply Subtype.ext
  apply Circle.exp_injOn_Icc (a := 0) (b := 1)
    (by have := Real.two_le_pi; linarith) x.property y.property
  have h := congrArg (fun z : Space ↦ z.val 0) he
  change Circle.exp ((x : ℝ) / 2 ^ 0) = Circle.exp ((y : ℝ) / 2 ^ 0) at h
  simpa using h

/-- The solenoid contains a nonconstant path. -/
theorem not_totallyPathDisconnectedSpace : ¬TotallyPathDisconnectedSpace Space := by
  intro h
  let p : Path (arcMap 0) (arcMap 1) :=
    { toFun := arcMap, continuous_toFun := arcMap.continuous, source' := rfl, target' := rfl }
  exact zero_ne_one (injective_arcMap (h.eq_of_joined _ _ ⟨p⟩))

/-- The solenoid is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace Space :=
  indecomposable.not_locallyConnectedSpace

/-- The solenoid is not path connected. -/
theorem not_pathPreconnectedSpace : ¬PathPreconnectedSpace Space :=
  indecomposable.not_pathPreconnectedSpace

/-- The solenoid is not biconnected. -/
theorem not_biconnected : ¬BiconnectedSpace Space := by
  let := TopologicalSpace.metrizableSpaceMetric Space
  exact not_biconnected_of_compact_metric

end TopologyByExample.DyadicSolenoid
