/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs

/-! # Trial amplitudes, regular records and the induced passage-time profile (pl:844–861, 911–913)
-/

@[expose] public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

/-- (u:trial) at length `s` with parameter `a` (pl:847–850): all `|t| ≤ 1`, `st ∈ ℤ`, `x ≥ 1`. -/
def UpperTailAt (P : Measure (Config 1)) (μ : PtNorm 1) (ρ : ℝ) (s : ℕ) (a : ℝ) : Prop :=
  ∀ y : ℤ, |(y : ℝ)| ≤ s → ∀ x : ℝ, 1 ≤ x →
    P {ω | envelopeB μ ρ (a * x) s ((y : ℝ) / s) <
        |(passageTime ω 0 (vtx s y) : ℝ) - s * slopeCost μ ((y : ℝ) / s)|} ≤
      ENNReal.ofReal (Real.exp (-x))

/-- `A(s)` (pl:844–847). -/
noncomputable def upperTailParam (P : Measure (Config 1)) (μ : PtNorm 1) (ρ : ℝ) (s : ℕ) : ℝ :=
  sInf {a : ℝ | 1 ≤ a ∧ UpperTailAt P μ ρ s a}

/-- The record property (u:reg) (pl:853–855), as a bound on admissible parameters. -/
def UpperRecordTail (P : Measure (Config 1)) (μ : PtNorm 1) (ρ : ℝ) (n : ℕ) (A : ℝ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → UpperTailAt P μ ρ s (A * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4)))

/-- The tail input of the pair estimate: free-time errors at every length `s` and slope
`|y/s| ≤ 1` are at most `D Ψ(v/x) B_{a(s)}(s, y/s)` outside probability `e^{−v}`
(pl:911–913; record regime: `a(s) = Z max(1,(s/n)^α)`, pl:912; u:regshape regime `x = Z = 1`,
  pl:1236). -/
def UpperTailProfile (P : Measure (Config 1)) (μ : PtNorm 1) (ρ D x : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ y : ℤ, |(y : ℝ)| ≤ s → ∀ v : ℝ, 1 ≤ v →
    P {ω | D * max (v / x) ((v / x) ^ 2) * envelopeB μ ρ (a s) s ((y : ℝ) / s) <
        |(passageTime ω 0 (vtx s y) : ℝ) - s * slopeCost μ ((y : ℝ) / s)|} ≤
      ENNReal.ofReal (Real.exp (-v))

end FPPCurvature
