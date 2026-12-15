/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Sensor.Slots

/-!
# Noise envelope

Per sensor and sector piece, the power leg sends up to some frequency
profile `full`. There is noise at certain levels with certain slopes; the
sensor will pick out the lower envelope.

-/

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.Beal.Sensor

/-- Noise parameters per piece. -/
structure Curve (N : ℕ) where
  /-- The `H` parameter of `Curve`, of type `ℝ`. -/
  H : ℝ
  /-- The q of `Curve`, of type `ℝ`. -/
  Q : ℝ
  /-- The level of `Curve`, of type `Fin (N+1) → ℝ`. -/
  level : Fin (N+1) → ℝ
  /-- The slope of `Curve`, of type `Fin (N+1) → ℝ`. -/
  slope : Fin (N+1) → ℝ

namespace Curve

variable {N : ℕ} (c : Curve N)

/-- Full sensor profile. -/
def full (r : ℝ) : ℝ := max 0 (c.H - c.Q / r)

/-- One noise line. -/
def line (j : Fin (N + 1)) (r : ℝ) : ℝ := c.level j + c.slope j / r

/-- Lower envelope. -/
def lid (r : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => c.line j r)

/-- Capped profile. -/
def cap (r : ℝ) : ℝ := min (c.full r) (c.lid r)

/-- Residual profile (part above the cap). -/
def resid (r : ℝ) : ℝ := c.full r - c.cap r

/-- The valid data for the sensor construction, with `Q` among its fields. -/
structure Valid : Prop where
  Q : 0 < c.Q
  level (j : Fin (N+1)) : 0 ≤ c.level j
  slope (j : Fin (N+1)) : 0 ≤ c.slope j

end Curve

end OAI.NumberTheory.Beal.Sensor
