/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Division estimates for the variational inequality -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Set Topology Filter MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace DivBound

/-- Nonnegative test compactly supported on the interior. -/
structure Test (Ω : Set E) (φ : E → ℝ) : Prop where
  smooth : ContDiff ℝ 1 φ
  nonneg : ∀ x, 0 ≤ φ x
  compact : HasCompactSupport φ
  loc : tsupport φ ⊆ interior Ω

/-- Integrand pairing a test with cost minus divergence. -/
def pairing (φ : E → ℝ) (F : E → E) (c : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ φ x (F x) + φ x * c x

end DivBound

/-- A continuous field and cost, satisfying div F ≤ c on the interior. -/
structure DivBound (Ω : Set E) (F : E → E) (c : E → ℝ) : Prop where
  continuousOn : ContinuousOn F Ω
  cost : ContinuousOn c Ω
  weak {φ : E → ℝ} (hφ : DivBound.Test Ω φ)
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] :
    0 ≤ ∫ x, DivBound.pairing φ F c x ∂μ

end OAI.NumberTheory.BSD.RADCOM
