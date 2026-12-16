/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Algebra.Order.Round
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.IntCaps.Chain
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates.Frame
public import LeanPool.FPPFluctuations.Lattice.ScCell.Estimate
public import LeanPool.FPPFluctuations.Lattice.ScPair.Defs
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Growth
import LeanPool.FPPFluctuations.Curvature.Natural.Assembly.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.PassageTime
import LeanPool.FPPFluctuations.Curvature.Upper.Theorem.Useful
import LeanPool.FPPFluctuations.Curvature.Upper.Force.Useful
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.PairTail
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.FreeConnect
import LeanPool.FPPFluctuations.Curvature.Lower.Angle.Finw08

/-! Unconditional exports for CD-SWAP. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- The envelope is bounded by the intrinsic scale on a bounded slope chart (pl:2131, 2237). -/
theorem envelopeB_le_mul_scaleR
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ K → ∀ s : ℝ, 1 ≤ s →
      envelopeB μ (1 / 10) 1 s t ≤ C * scaleR μ s t := by
  exact @envelopeB_le_mul_scaleR_of_inputs
    @int_envelope_le_scaleR_of_useful
    F _ hF P _ hP μ hμ K hK

/-- Variance is comparable to the squared intrinsic scale (pl:1813–1816, 2237). -/
theorem evariance_passageTime_scaleR_bounds
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 1 ≤ K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ K → ∀ n : ℕ, 1 ≤ n →
      MemLp (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) 2 P ∧
      ENNReal.ofReal ((c * scaleR μ n t) ^ 2) ≤
          evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
      evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ≤
          ENNReal.ofReal ((C * scaleR μ n t) ^ 2) := by
  exact @evariance_passageTime_scaleR_bounds_of_inputs
    @passageTime_moments_le_envelopeB
    @int_envelope_le_scaleR_of_useful
    @int_passageTime_scaleR_bounds_of_useful
    F _ hF P _ hP μ hμ K hK

/-- The negative deviation transfers to a bounded slope chart (pl:1817–1820, 2237). -/
theorem measure_passageTime_lt_sub_scaleR
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 1 ≤ K) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ K → ∀ n : ℕ, n₀ ≤ n →
      ENNReal.ofReal η ≤ P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
        n * slopeCost μ t - η * scaleR μ n t} := by
  exact @measure_passageTime_lt_sub_scaleR_of_inputs
    @int_negative_deviation_of_useful
    @int_envelope_le_scaleR_of_useful
    @le_mul_scaleR_mul_envelopeB_pow_three
    F _ hF P _ hP μ hμ K hK

/-- The length ratios and the quarter-power lower bound on a bounded slope chart (pl:1822, 2237). -/
theorem scaleR_growth
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 1 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t := by
  exact @scaleR_growth_of_inputs
    @int_envelope_le_scaleR_of_useful
    @le_mul_scaleR_mul_envelopeB_pow_three
    F _ hF P _ hP μ hμ K hK

/-- The pair estimate on `|t| ≤ T`, given the central passage-time tail. -/
theorem measure_pair_tail_of_abs_le
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (T : ℝ) (_hT : 1 ≤ T) (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ T →
      ∀ n : ℕ, 1 ≤ n → ∀ q w : ℝ, 0 < q → 0 < w → envelopeB μ (1 / 10) 1 n t ≤ K * q →
      w ≤ q ^ 2 →
      ∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ 2 * T →
      ∀ v : ℝ, 1 ≤ v →
        P {ω | C * q * v ^ 2 * (intTimeFactor ((m : ℝ) / n) +
            Real.sqrt (|(j - t * m) / w|)) <
          |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
            m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v)) := by
  exact @measure_pair_tail_of_abs_le_of_inputs
    @measure_abs_passageTime_sub_gt_le_envelopeB
    F _ hF P _ hP μ hμ T _hT K hK

/-- The free cap estimate on `|t| ≤ T ≤ 2`, given the central tail and strict convexity. -/
theorem measure_free_connect_of_abs_le
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (T : ℝ) (hT : 1 ≤ T) (hT₂ : T ≤ 2)
    (K : ℝ) (hK : 1 ≤ K) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 32 ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ T →
        ∀ n : ℕ, n₀ ≤ n → ∀ q w : ℝ, ∀ hq : 0 < q,
        0 < w → scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t →
        envelopeB μ (1 / 10) 1 n t ≤ K * q →
        (n : ℝ) * secondDiff μ t (w / n) = q →
        ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
          P {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - a * n| ≤ θ * a * n ∧
            |(d.2 0 : ℝ) - t * d.1| ≤ θ * a * w ∧
            (C * a ^ (1 / 10 : ℝ) * v ^ 2 <
                intFreeCost μ t (symmSecant μ t (w / n)) q hq ω x (x + d) ∨
              C * a ^ (1 / 10 : ℝ) * v ^ 2 <
                intFreeCost μ t (symmSecant μ t (w / n)) q hq ω (x - d) x)} ≤
            ENNReal.ofReal (C * Real.exp (-v)) := by
  exact @measure_free_connect_of_abs_le_of_inputs
    @measure_abs_passageTime_sub_gt_le_envelopeB
    @strictConvex_timeConstant_of_useful
    F _ hF P _ hP μ hμ T hT hT₂ K hK

end FPPCurvature
