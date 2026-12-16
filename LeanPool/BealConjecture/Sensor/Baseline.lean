/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Sensor.PowerSensors
public import LeanPool.BealConjecture.Sensor.Curve
public import LeanPool.BealConjecture.Bose
public import LeanPool.BealConjecture.ScaledModel
public import LeanPool.BealConjecture.Cone.Price

/-! The baseline for sensor prices (). -/

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.Beal.WindowPrice.Mux

open Cone Sensor MeasureTheory OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] {X : Type} {A : Env X} {J D : Type} {N : ℕ}
  (P : Mux K A J D N)

open scoped Classical in
/-- The curve of type `Curve N where H` used in the sensor construction. -/
def curve (h T : ℝ) (γ : Fin (N + 1) → ℝ) (i : D) (a : P.Piece i) : Curve N where
  H := height h T
  Q := P.floorScore h T i
  level j := P.level h T ⟨i,j,a⟩
  slope j := P.coeffScore h T i j + γ j

variable [Fintype J] [Fintype D] [Finite X]

open scoped Classical in
/-- Stage baseline. Depends on seed parameter and radial measures. -/
def baseCost (h T b : ℝ) (μ : Sector → Measure ℝ) : ℝ :=
  (∑ s, A.drift (up (P.off s * (h*T)))) +
  (∑ u : P.Noise, (Env.atom u.2.2.val (Seed b)).drift (up (P.level h T u))) +
  ∑ i, ∑ a, ∫ r, (P.curve h T 0 i a).resid r ∂(μ a.val)

variable [NumberField K] {v : FinPlace K} {κ : ℝ}

open scoped Classical in
/-- Baseline, possibly unbounded through zoom. -/
def baseline (h T : ℝ) (L : ScaledModel v κ) (b : L.I → ℝ) : Asymptotic L.u :=
  Asymptotic.mk L.u fun k => P.baseCost h T (b k) (fun I => (L.lab k).μ I (L.b k))

end OAI.NumberTheory.Beal.WindowPrice.Mux
