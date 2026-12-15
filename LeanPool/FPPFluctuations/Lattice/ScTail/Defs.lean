/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs

/-!
# Tail parameters and records for the lattice fluctuation scale

These definitions encode the trial bound and the regularity of records in
`scales.tex`, lines 197–212.
-/

@[expose] public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-- Tail bound at a given length, uniform over the prescribed terminal slopes. -/
def ScTailAt (P : Measure (Config 1)) (μ : PtNorm 1) (ρ : ℝ) (s : ℕ) (a : ℝ) : Prop :=
  ∀ y : ℤ, |(y : ℝ)| ≤ 2 * s → ∀ x : ℝ, 1 ≤ x →
    P {ω | envelopeB μ ρ (a * x) s ((y : ℝ) / s) <
        |(passageTime ω 0 (vtx s y) : ℝ) - s * slopeCost μ ((y : ℝ) / s)|} ≤
      ENNReal.ofReal (Real.exp (-x))

/-- Tail bound with the scale allowance relative to record `n`. -/
def ScRecordTail (P : Measure (Config 1)) (μ : PtNorm 1) (ρ : ℝ) (n : ℕ) (A : ℝ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ScTailAt P μ ρ s (A * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4)))

/-- Infimum of the admissible tail parameters at length `s`. -/
noncomputable def scTailParam (P : Measure (Config 1)) (μ : PtNorm 1) (ρ : ℝ) (s : ℕ) : ℝ :=
  sInf {a : ℝ | 1 ≤ a ∧ ScTailAt P μ ρ s a}

end FPPLattice

end
