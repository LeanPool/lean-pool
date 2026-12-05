/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.MeasuredManifold
public import LeanPool.ExoticFourSphere.Yamabe.NormedInstances.Basic
public import LeanPool.ExoticFourSphere.Yamabe.Fredholm.RestrictedGaugeGroup
public import LeanPool.ExoticFourSphere.Yamabe.Gauge.SobolevOrder
public import LeanPool.ExoticFourSphere.Yamabe.Gauge.MonopoleMap
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.BackgroundDefs
public import LeanPool.ExoticFourSphere.Yamabe.Degree.GaugeDegree

/-!
# Monopole count

Smooth-facing closed invariants: index, determinant gauge character, absolute degree.
See also `ExoticFourSphere.Yamabe.Fredholm.MonopoleCount`.
-/

namespace ExoticFourSphere

noncomputable section
public section

namespace Yamabe.Fredholm
open Set Filter Manifolds Sobolev Gauge Monopole
open scoped Topology Yamabe.NormedInstances

venues X E
variable [DimensionLEFour E] [Boundaryless X] [CompactSpace X]

section
variable (q : Equation X) (B : Bundle X SpinGaugeGroup) (S : GaugeCondition X) (W
  : Configuration X → Prop)

/-- Elliptic index, subtracting infinitesimal gauge. -/
@[expose] def monopoleIndex : ℤ := by
  classical
  exact if h : Fact (B.Regular ⊤) then
    letI := h
    (Degree.linearization (configurationAction B (gaugeOrder + 1)) (monopoleMap B q gaugeOrder)
      0).index
  else 0

/-- Determinant gauge character is positive. Use on smooth or Sobolev gauges. -/
@[expose] def PreservesOrientation (h : X → SpinGaugeGroup) : Prop := by
  classical
  exact if hB : Fact (B.Regular ⊤) then
    letI := hB
    ∀ g : SobolevGaugeGroup B (gaugeOrder + 2), g.val = h →
      Degree.PreservesOrientation (configurationAction B (gaugeOrder + 1)) (outputRepresentation B
        gaugeOrder) (monopoleMap B q gaugeOrder) g
  else True

/-- Index and orientation conditions allowing a ℤ-valued degree. -/
structure HasIntegralCount : Prop where
  index : monopoleIndex q B = 0
  pos : ∀ h : X → SpinGaugeGroup, B.Gauge B ⊤ h → h ∈ S → PreservesOrientation q B h

/-- Absolute count on an isolated solution set W for the gauge cut S. Zero without integrality. -/
@[expose] def count : ℕ := by
  classical
  exact if HasIntegralCount q B S then
    if h : Fact (B.Regular ⊤) then
      letI := h
      Degree.absoluteDegree (cutConfigurationAction B S) (cutOutputRepresentation B S)
        (monopoleMap B q gaugeOrder) (sobolevLocus q B S W)
    else 0
  else 0

/-- Absolute count; none without integrality. -/
@[expose] def count? : Option ℕ := by
  classical
  exact if HasIntegralCount q B S then some (count q B S W) else none

end

variable {q : Equation X} {B : Bundle X SpinGaugeGroup} {S : GaugeCondition X} {W
  : Configuration X → Prop}

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
theorem count_of_not (h : ¬ HasIntegralCount q B S) : count q B S W = 0 := by
  rw [count, ite_eq_right h]

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
theorem count?_eq_some_iff (n : ℕ) :
    count? q B S W = some n ↔ HasIntegralCount q B S ∧ count q B S W = n := by
  by_cases h : HasIntegralCount q B S <;> simp [count?, h]

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
theorem count?_eq_none_iff :
    count? q B S W = none ↔ ¬ HasIntegralCount q B S := by
  by_cases h : HasIntegralCount q B S <;> simp [count?, h]

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
theorem count?_some (h : HasIntegralCount q B S) :
    count? q B S W = some (count q B S W) :=
  (count?_eq_some_iff _).2 ⟨h, rfl⟩

end Yamabe.Fredholm

end

end

end ExoticFourSphere
