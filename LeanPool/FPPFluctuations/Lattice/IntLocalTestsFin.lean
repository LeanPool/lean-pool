/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntWindow
import LeanPool.FPPFluctuations.Lattice.IntLocalTests
import LeanPool.FPPFluctuations.Lattice.IntWindowFin
import LeanPool.FPPFluctuations.Lattice.IntLocalCaps.Finishing

/-! Unconditional exports for INT-LOCAL-TESTS. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

theorem int_local_variance_tests
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hplateau : ∀ k : ℝ, 1 ≤ k → ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (k * n j) (t j) = k ^ (1 / 10 : ℝ) * envelopeB μ (1 / 10) 1 (n j) (t
        j))
    (hnear : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ 2 * scaleR μ (n j) (t j))
    (h : ℚ) (hh : 0 < h) (η : ℝ) (hη : 0 < η)
    (hcheap : ∀ᶠ j in atTop, ENNReal.ofReal η ≤ P (intCheapEvent μ (n j) (t j) h η))
    (M : ℝ) (hM : 0 < M) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∃ R p : ℝ, 0 < R ∧ 0 < p ∧
        ∀ᶠ j in atTop, ∀ a i : ℤ,
          let N := L * n j
          let Q := envelopeB μ (1 / 10) 1 N (t j)
          ∃ w : ℝ, ∃ hw : 0 < w,
            (N : ℝ) * secondDiff μ (t j) (w / N) = Q ∧
            ENNReal.ofReal p ≤ P (intLocalTest μ (t j)
              (symmSecant μ (t j) (w / N)) Q w M R hw a (a + N) i) := by
  exact int_local_variance_tests_of_inputs (Adm := fun F _ => F {minWeight F} < 1 / 2)
    @int_measure_windowed_cheap_crossing
    @int_measure_windowed_caps F hexp hatom P hP μ hμ n t hn ht hplateau hnear h hh η hη hcheap M hM

end FPPLattice
