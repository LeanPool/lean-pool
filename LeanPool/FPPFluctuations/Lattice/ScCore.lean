/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.ScClose
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges

/-!
# Lattice record bounds in both tail-parameter regimes

The large-parameter estimate in `scales.tex`, lines 304–354, and the
bounded-parameter closure at line 587 give one record bound with a common
amplitude threshold.
-/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-- Specialize the positive-tail input to close the bounded record regime. -/
theorem sc_bounded_of_atom_lt_half_of_inputs
    (h_sc_upper_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
        (_hρ' : ρ < 1 / 2) (X₀ : ℝ) (n : ℕ → ℕ) (A x : ℕ → ℝ) (y : ℕ → ℤ)
        (_hA : Tendsto A atTop atTop) (_hn : ∀ j, 1 ≤ n j) (_hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
        (_hy : ∀ j, |(y j : ℝ)| ≤ 2 * n j) (_hreg : ∀ j, ScRecordTail P μ ρ (n j) (A j))
        (_hfail : ∀ j, ENNReal.ofReal (Real.exp (-x j)) <
          P {ω | envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / 4 <
            |(passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)|}),
        ∀ η : ℝ, 0 < η → Tendsto (fun j => P {ω | η * envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) /
          n j) <
            (passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)}) atTop
              (𝓝 0))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) (X₀ : ℝ) (hX₀ : 1 ≤ X₀) :
    ∃ A₂ : ℝ, 1 ≤ A₂ ∧ ∀ (n : ℕ) (A : ℝ), 1 ≤ n → A₂ ≤ A → ScRecordTail P μ ρ n A →
      ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, 1 ≤ x → x ≤ X₀ →
        P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
            |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
          ENNReal.ofReal (Real.exp (-x)) := by
  exact sc_bounded_of_scUpper F hexp (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP μ hμ ρ
    hρ hρ'
    (h_sc_upper_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ') X₀ hX₀

/-- Join the large and bounded record regimes at the large-regime cutoff. -/
theorem sc_core_of_atom_lt_half_of_inputs
    (h_sc_large_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
        (_hρ' : ρ < 1 / 2),
        ∃ X₀ A₁ : ℝ, 1 ≤ X₀ ∧ 1 ≤ A₁ ∧ ∀ (n : ℕ) (A : ℝ), 1 ≤ n → A₁ ≤ A → ScRecordTail P μ ρ n A →
          ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, X₀ ≤ x →
            P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
                |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
              ENNReal.ofReal (Real.exp (-x)))
    (h_sc_upper_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
        (_hρ' : ρ < 1 / 2) (X₀ : ℝ) (n : ℕ → ℕ) (A x : ℕ → ℝ) (y : ℕ → ℤ)
        (_hA : Tendsto A atTop atTop) (_hn : ∀ j, 1 ≤ n j) (_hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
        (_hy : ∀ j, |(y j : ℝ)| ≤ 2 * n j) (_hreg : ∀ j, ScRecordTail P μ ρ (n j) (A j))
        (_hfail : ∀ j, ENNReal.ofReal (Real.exp (-x j)) <
          P {ω | envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / 4 <
            |(passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)|}),
        ∀ η : ℝ, 0 < η → Tendsto (fun j => P {ω | η * envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) /
          n j) <
            (passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)}) atTop
              (𝓝 0))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ (n : ℕ) (A : ℝ), 1 ≤ n → A₀ ≤ A → ScRecordTail P μ ρ n A →
      ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, 1 ≤ x →
        P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
            |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
          ENNReal.ofReal (Real.exp (-x)) := by
  obtain ⟨X₀, A₁, hX₀, hA₁, hlarge⟩ :=
    h_sc_large_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
  obtain ⟨A₂, _hA₂, hbounded⟩ :=
    sc_bounded_of_atom_lt_half_of_inputs h_sc_upper_of_atom_lt_half
      F hexp hatom P hP μ hμ ρ hρ hρ' X₀ hX₀
  refine ⟨max A₁ A₂, hA₁.trans (le_max_left A₁ A₂), ?_⟩
  intro n A hn hA hrecord y hy x hx
  rcases le_total X₀ x with hlarge_x | hbounded_x
  · exact hlarge n A hn ((le_max_left A₁ A₂).trans hA) hrecord y hy x hlarge_x
  · exact hbounded n A hn ((le_max_right A₁ A₂).trans hA) hrecord y hy x hx hbounded_x

end FPPLattice

end
