/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.Syntax
public import Mathlib.Probability.ProductMeasure

/-!
# Event fractions

Independent coordinates, conditional on log-frequency and age.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones

open MeasureTheory Set

/-- Lebesgue measure restricted to `(0, 1]`. -/
def intervalLaw : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure intervalLaw :=
  ⟨by simp [intervalLaw]⟩

/-- The product measure of independent uniform `(0, 1]` coordinates indexed by `ℕ`. -/
def noise : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ => intervalLaw)

instance : IsProbabilityMeasure noise := by unfold noise; infer_instance

/-- The set of noise sequences `u` for which the event holds at `x` with coordinates `u i * h i`. -/
def Event.region (e : Event) (h : ℕ → ℝ) (x : ℝ × ℝ) : Set (ℕ → ℝ) :=
  {u | e.Holds x (fun i => u i * h i)}

/-- The probability under `noise` of the event's region at `x`. -/
def Event.share (e : Event) (h : ℕ → ℝ) (x : ℝ × ℝ) : ℝ :=
  noise.real (e.region h x)

/-- Expected length fraction. Usually take `h` to be `sh.cap p`. -/
def Event.frac (e : Event) (h : ℕ → ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  e.share (fun i => h i x.1) x

end OAI.NumberTheory.BSD.RADCOM.Cones
