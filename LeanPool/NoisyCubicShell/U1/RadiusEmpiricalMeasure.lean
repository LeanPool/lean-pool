/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Empirical law on initial radii -/

@[expose] public section

namespace U1.N5

open Finset MeasureTheory
open scoped ENNReal

noncomputable section

/-- The uniform empirical law on the radii 1 through N+1, with repetitions retained. -/
def radiusEmpiricalMeasure {Ω : Type*} [MeasurableSpace Ω] (x : ℕ → Ω) (N : ℕ) :
    ProbabilityMeasure Ω :=
  by
  refine ⟨((N + 1 : ℕ) : ℝ≥0∞)⁻¹ • (∑ i ∈ range (N + 1), Measure.dirac (x (i + 1))), ⟨?_⟩⟩
  rw [smul_apply, smul_eq_mul, sum_apply]
  simp only [measure_univ, sum_const, card_range, Nat.cast_add, Nat.cast_one, nsmul_eq_mul,
    mul_one]
  apply ENNReal.inv_mul_cancel <;> simp

end
end U1.N5
