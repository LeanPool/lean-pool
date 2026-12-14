/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.IntWindow
public import LeanPool.FPPFluctuations.Lattice.IntCuts.Defs
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
public import Mathlib.Algebra.Order.Round
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Curvature.Natural.Assembly.Comparison
import LeanPool.FPPFluctuations.Lattice.IntLocalTests
import LeanPool.FPPFluctuations.Curvature.Natural.Windows.Finw08
import LeanPool.FPPFluctuations.Lattice.IntCompare
import LeanPool.FPPFluctuations.Curvature.Natural.Inputs.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Negative.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Assembly.Regularity
import LeanPool.FPPFluctuations.Lattice.IntRegular
import LeanPool.FPPFluctuations.Lattice.IntRegularFinal
import LeanPool.FPPFluctuations.Lattice.IntConnect
import LeanPool.FPPFluctuations.Curvature.Natural.Assembly.PassageTime
import LeanPool.FPPFluctuations.Lattice.IntNegative
import LeanPool.FPPFluctuations.Lattice.IntMain
import LeanPool.FPPFluctuations.Lattice.IntMainFinal
import LeanPool.FPPFluctuations.Lattice.IntNegative.Finite

/-! Unconditional exports for CD-NATFIN. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- Local variance tests under (U), given the INT engine and the window estimates. -/
theorem int_local_variance_tests_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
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
  exact @int_local_variance_tests_of_useful_of_inputs
    @int_local_variance_tests_of_inputs
    @int_measure_windowed_cheap_crossing_of_useful
    @int_measure_windowed_caps_of_useful
    F _ hexp hU P _ hP μ hμ n t hn ht hplateau hnear h hh η hη hcheap M hM

/-- The upper envelope comparison under (U), given the INT engine and its inputs. -/
theorem int_envelope_le_scaleR_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
      envelopeB μ (1 / 10) 1 s t ≤
        C * scaleR μ s t := by
  exact @int_envelope_le_scaleR_of_useful_of_inputs
    @int_envelope_le_scaleR_of_inputs
    @measure_abs_passageTime_round_sub_gt_le_envelopeB_input_of_useful
    @secondDiff_le_rpow_input_of_useful
    @int_cheap_subseq_of_envelope_le_of_useful
    @int_measure_good_cuts_of_useful
    @int_local_variance_tests_of_useful
    F _ hexp hU P _ hP μ hμ

/-- Scale growth and circle regularity under (U), with the comparison supplied at the given law. -/
theorem int_scaleR_growth_and_isC1HolderOnCircle_of_envelope_comparison_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (hcompare :
      ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
            envelopeB μ (1 / 10) 1 s t ≤
              C * scaleR μ s t) :
    IsC1HolderOnCircle μ (1 / 2) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
        c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
        c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t := by
  exact @int_scaleR_growth_and_isC1HolderOnCircle_of_envelope_comparison_of_useful_of_inputs
    @int_scaleR_growth_and_isC1HolderOnCircle_of_envelope_comparison_of_inputs
    @strictConvex_timeConstant_input_of_useful
    @scaleR_mul_envelopeB_pow_three_ge_input_of_useful
    @slopeCost_deriv_holder_input_of_useful
    F _ hexp hU P _ hP μ hμ hcompare

/-- Scale growth and circle regularity under (U), given the INT engine and its inputs. -/
theorem int_scaleR_growth_and_isC1HolderOnCircle_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    IsC1HolderOnCircle μ (1 / 2) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
        c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
        c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t := by
  exact @int_scaleR_growth_and_isC1HolderOnCircle_of_useful_of_inputs
    @int_scaleR_growth_and_isC1HolderOnCircle_of_inputs
    @strictConvex_timeConstant_input_of_useful
    @scaleR_mul_envelopeB_pow_three_ge_input_of_useful
    @slopeCost_deriv_holder_input_of_useful
    @int_envelope_le_scaleR_of_useful
    F _ hexp hU P _ hP μ hμ

/-- Free connections at the intrinsic scale under (U), given the INT engine and its inputs. -/
theorem int_free_connect_at_scaleR_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 32 ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 →
        ∀ n : ℕ, n₀ ≤ n → ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
          let q := scaleR μ n t
          let w := q ^ 2
          let b := symmSecant μ t (w / n)
          P {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - a * n| ≤ θ * a * n ∧
            |(d.2 0 : ℝ) - t * d.1| ≤ θ * a * w ∧
            (C * a ^ (1 / 10 : ℝ) * v ^ 2 * q <
              (passageTime ω x (x + d) : ℝ) - scLinear μ t b d ∨
              C * a ^ (1 / 10 : ℝ) * v ^ 2 * q <
                (passageTime ω (x - d) x : ℝ) - scLinear μ t b d)} ≤
            ENNReal.ofReal (C * Real.exp (-v)) := by
  exact @int_free_connect_at_scaleR_of_useful_of_inputs
    @int_free_connect_at_scaleR_of_inputs
    @int_free_connect_of_useful
    @int_envelope_le_scaleR_of_useful
    F _ hexp hU P _ hP μ hμ

/-- Negative deviation under (U), given the INT engine and its inputs. -/
theorem int_negative_deviation_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
      ENNReal.ofReal c ≤ P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
        n * slopeCost μ t - c * scaleR μ n t} := by
  exact @int_negative_deviation_of_useful_of_inputs
    @int_negative_deviation_of_inputs
    @int_envelope_le_scaleR_of_useful
    @int_cheap_subseq_of_envelope_le_of_useful
    @measure_abs_passageTime_round_sub_gt_le_envelopeB_input_of_useful
    F _ hexp hU P _ hP μ hμ

/-- Passage-time bounds under (U), with comparison and negative deviation supplied at the given law.
-/
theorem int_passageTime_scaleR_bounds_of_envelope_comparison_of_negative_deviation_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (hcompare :
      ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
            envelopeB μ (1 / 10) 1 s t ≤
              C * scaleR μ s t)
    (hnegative :
      ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
            ENNReal.ofReal c ≤ P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
              n * slopeCost μ t - c * scaleR μ n t}) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
      AEMeasurable (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
      ENNReal.ofReal ((c * scaleR μ n t) ^ 2) ≤
          evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
      evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ≤
          ENNReal.ofReal ((C * scaleR μ n t) ^ 2) ∧
      (∀ x : ℝ, 1 ≤ x →
        P {ω | C * x ^ 2 * scaleR μ n t <
            |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
          ENNReal.ofReal (Real.exp (-x))) ∧
      ENNReal.ofReal c ≤
        P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
            n * slopeCost μ t - c * scaleR μ n t} := by
  exact @passageTime_scaleBounds_of_envelope_and_negativeDeviation
    @int_passageTime_scaleR_bounds_of_envelope_comparison_of_negative_deviation_of_inputs
    @measure_abs_passageTime_round_sub_gt_le_envelopeB_input_of_useful
    @secondDiff_le_rpow_input_of_useful
    F _ hexp hU P _ hP μ hμ hcompare hnegative

/-- Passage-time bounds under (U), given the INT engine and its inputs. -/
theorem int_passageTime_scaleR_bounds_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
      AEMeasurable (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
      ENNReal.ofReal ((c * scaleR μ n t) ^ 2) ≤
          evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
      evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ≤
          ENNReal.ofReal ((C * scaleR μ n t) ^ 2) ∧
      (∀ x : ℝ, 1 ≤ x →
        P {ω | C * x ^ 2 * scaleR μ n t <
            |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
          ENNReal.ofReal (Real.exp (-x))) ∧
      ENNReal.ofReal c ≤
        P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
            n * slopeCost μ t - c * scaleR μ n t} := by
  exact @int_passageTime_scaleR_bounds_of_useful_of_inputs
    @int_passageTime_scaleR_bounds_of_atom_lt_half_of_inputs
    @measure_abs_passageTime_round_sub_gt_le_envelopeB_input_of_useful
    @secondDiff_le_rpow_input_of_useful
    @int_envelope_le_scaleR_of_useful
    @int_negative_deviation_of_useful
    F _ hexp hU P _ hP μ hμ

/-- Finite cheap durations under (U) with the envelope comparison discharged (pl:2220–2221). -/
theorem exists_finite_cheap_durations_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ H : Finset ℚ, H.Nonempty ∧ (∀ h ∈ H, 0 < h) ∧
      ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
        ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
          ∃ h ∈ H, ENNReal.ofReal η ≤ P (intCheapEvent μ n t h η) := by
  exact @exists_finite_cheap_durations_of_useful_of_inputs
    @int_exists_finite_cheap_durations_of_inputs
    @int_cheap_subseq_of_envelope_le_of_useful
    @int_envelope_le_scaleR_of_useful
    F _ hF P _ hP μ hμ

/-- The time constant on the unit circle is `C^{1,1/2}` from the joint growth and regularity bound
(pl:1825).
-/
theorem isC1HolderOnCircle_half
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    IsC1HolderOnCircle μ (1 / 2) := by
  exact @isC1HolderOnCircle_half_of_inputs
    @int_scaleR_growth_and_isC1HolderOnCircle_of_useful
    F _ hF P _ hP μ hμ

end FPPCurvature
