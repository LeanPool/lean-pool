/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

public import LeanPool.OddZetaValues.Tensor.Sensor.Game
public import LeanPool.OddZetaValues.Tensor.Sensor.GateAPI

/-! # Sensor principle assembly interface

We derive the sensor from a separated, single-target core obligation. This way the
price/multiplicity argument does not need to know anything about the place transfer
argument; the interface is only the existence of an integral functional satisfying
some identities.
-/

public section
namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

/-- Core multiplicity obstruction (on the target's compact port sizes only). -/
class SensorCore : Prop where
  core (s : Target) : s.Admissible → Core s

/-- Sensor, also without the catalyst bound. -/
class SensorStrong : Prop where
  defender (s : Target) : s.Admissible → Nonempty (Defender s)

theorem SensorPrinciple.assemblyStep (sensorStrong : SensorStrong) : SensorPrinciple :=
  ⟨fun s h => sensorStrong.defender s h.admissible⟩

end OAI.NumberTheory.Transcendence.Tensor.Sensor
