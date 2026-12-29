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
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Curvature.Profile.Double.Greedy
import LeanPool.FPPFluctuations.Curvature.Profile.Positive.Moments
import LeanPool.FPPFluctuations.Curvature.Profile.Positive.Negative
import LeanPool.FPPFluctuations.Curvature.Profile.Positive.Trial
import LeanPool.FPPFluctuations.Lattice.RegMean.Coupling
import LeanPool.FPPFluctuations.Lattice.RegMean.Lower
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Positive mean, variance and moment bounds for free-endpoint reduced strip costs. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem positive_width_cast (s : ℕ) (hs : 2 ≤ s) : 2 ≤ |(s : ℤ) - 0| := by
  rw [sub_zero, abs_of_nonneg (Int.natCast_nonneg s)]
  exact_mod_cast hs

private theorem positive_round_slope_bound (t : ℝ) (ht : |t| ≤ 5 / 4) (s : ℕ) (hs : 2 ≤ s) :
    |(round ((s : ℝ) * t) : ℝ) / s| ≤ 2 := by
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hpos : (0 : ℝ) < s := by linarith only [hsR]
  let y := (round ((s : ℝ) * t) : ℝ)
  have he : |y - s * t| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round _
  change |y / (s : ℝ)| ≤ _
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc
    |y| ≤ |y - s * t| + |(s : ℝ) * t| := by
      simpa only [sub_zero] using abs_sub_le y ((s : ℝ) * t) 0
    _ ≤ 2 * s := by
      rw [abs_mul, abs_of_pos hpos]
      linarith only [he, hsR, mul_le_mul_of_nonneg_left ht hpos.le]

/-- The statement assumed as `h_flat_mean_nonneg_posPart_le_of_useful` in
`flat_mean_variance_moments_of_useful_of_inputs`. -/
private abbrev FlatMeanNonnegPosPartLeOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
    UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 7 / 4 → ∀ s : ℕ, 2 ≤ s → ∀ a a' x : ℤ, |a' - a| = s →
          (∀ k : ℕ, Integrable
            (fun ω => |(regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal| ^ k) P) ∧
          0 ≤ ∫ ω, (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal ∂P ∧
          ∫ ω, max 0 (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal ∂P ≤
            C * scaleR μ s t

/-- The statement assumed as `h_many_reducedCost_lower_of_useful` in
`flat_mean_variance_moments_of_useful_of_inputs`. -/
private abbrev ManyReducedCostLowerOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
    UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 1 ≤ s → ∀ a : ℤ, ∀ h : ℝ,
          (∀ k : ℝ, 1 ≤ k → k ≤ s →
            P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
                x.1 = a ∧ h ≤ x.2 0 ∧ (x.2 0 : ℝ) ≤ h + scaleW μ s t ∧ y.1 = a + s ∧
                reducedCost μ t (deriv (slopeCost μ) t) ω π <
                  c * |lineOffset t 0 (y - x)| / scaleR μ (s / k) t - C * k * scaleR μ (s / k) t} ≤
              ENNReal.ofReal (C * Real.exp (-(c * k)))) ∧
          (∀ v : ℝ, 1 ≤ v →
            P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
                x.1 = a ∧ h ≤ x.2 0 ∧ (x.2 0 : ℝ) ≤ h + scaleW μ s t ∧ y.1 = a + s ∧
                reducedCost μ t (deriv (slopeCost μ) t) ω π <
                  c * |lineOffset t 0 (y - x)| / scaleR μ s t - C * v * scaleR μ s t} ≤
              ENNReal.ofReal (C * Real.exp (-(c * v))))

/-- The statement assumed as `h_tangent_secondDiff_scaleR_powers_of_useful` in
`flat_mean_variance_moments_of_useful_of_inputs`. -/
private abbrev TangentSecondDiffScaleRPowersOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ p₀ p₁ β₀ β₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 1 / 10 ≤ β₀ ∧ β₀ ≤ β₁ ∧ β₁ < 1 / 2 ∧
          0 < c ∧ 0 < C ∧ 0 < u₀ ∧
          ∀ t : ℝ, |t| ≤ 5 / 4 →
            (∀ u : ℝ, 0 < u → u ≤ u₀ →
              0 < secondDiff μ t u ∧
              c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) u ∧
              regTangent μ t (deriv (slopeCost μ) t) u ≤ C * secondDiff μ t u ∧
              c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) (-u) ∧
              regTangent μ t (deriv (slopeCost μ) t) (-u) ≤ C * secondDiff μ t u ∧
              c * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u))) ≤
                secondDiff μ t u ∧
              secondDiff μ t u ≤
                C * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u)))) ∧
            (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
              c * (v / u) ^ p₀ * secondDiff μ t u ≤ secondDiff μ t v ∧
              secondDiff μ t v ≤ C * (v / u) ^ p₁ * secondDiff μ t u) ∧
            (∀ r s : ℝ, 1 ≤ r → r ≤ s →
              c * (s / r) ^ β₀ * scaleR μ r t ≤ scaleR μ s t ∧
              scaleR μ s t ≤ C * (s / r) ^ β₁ * scaleR μ r t)

/-- The statement assumed as `h_measure_passageTime_lt_sub_scaleR` in
`flat_mean_variance_moments_of_useful_of_inputs`. -/
private abbrev MeasurePassageTimeLtSubScaleRInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
        F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ K → ∀ n : ℕ, n₀ ≤ n →
          ENNReal.ofReal η ≤ P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
            n * slopeCost μ t - η * scaleR μ n t}

/-- The statement assumed as `h_scaleR_growth` in
`flat_mean_variance_moments_of_useful_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
        F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
          c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The statement assumed as `h_measure_stripTime_gt_passageTime_add_le_of_useful` in
`flat_mean_variance_moments_of_useful_of_inputs`. -/
private abbrev MeasureStripTimeGtPassageTimeAddLeOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0)
        [IsProbabilityMeasure F] (_hU : UsefulLaw F) (P : Measure (Config 1))
        [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (κ : ℝ) (_hκ : 0 < κ),
        ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, ∃ Cq : ℝ, 0 < Cq ∧ ∀ n : ℕ, 2 ≤ n → ∀ a i z : ℤ,
          |deriv (slopeCost μ) (((z : ℝ) - i) / n)| ≤ μ.val (pt2 0 1) - κ →
            P {ω | (passageTime ω (vtx a i) (vtx (a + n) z) : ℝ≥0∞) +
                  ENNReal.ofReal (C * Real.log n ^ C) <
                stripTime a (a + n) ω (vtx a i) (vtx (a + n) z)} ≤
              ENNReal.ofReal (Cq * (n : ℝ) ^ (-q))

/-- The statement assumed as `h_exists_abs_deriv_slopeCost_le_of_useful` in
`flat_mean_variance_moments_of_useful_of_inputs`. -/
private abbrev ExistsAbsDerivSlopeCostLeOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ),
        ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, |t| ≤ T →
          |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - κ

/-- The statement assumed as `h_envelopeB_le_mul_scaleR` in
`flat_mean_variance_moments_of_useful_of_inputs`. -/
private abbrev EnvelopeBLeMulScaleRInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hF : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ K → ∀ s : ℝ, 1 ≤ s →
          envelopeB μ (1 / 10) 1 s t ≤ C * scaleR μ s t

/-- The statement assumed as `h_measure_abs_passageTime_round_sub_gt_le_envelopeB` in
`flat_mean_variance_moments_of_useful_of_inputs`. -/
private abbrev MeasureAbsPassageTimeRoundSubGtLeEnvelopeBInput : Prop :=
    ∀ (F : Measure ℝ≥0)
        [IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure
        P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
        (_hρ' : ρ < 1 / 2) (K : ℝ),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ K → ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 1 ≤ x →
          P {ω | C * x ^ 2 * envelopeB μ ρ 1 n t <
              |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
            ENNReal.ofReal (Real.exp (-x))

/-- The proof of `flat_mean_variance_moments_of_useful_of_inputs`, stated with names for its long
hypotheses. -/
private theorem flat_mean_variance_moments_of_useful_of_inputs_core
    (h_flat_mean_nonneg_posPart_le_of_useful : FlatMeanNonnegPosPartLeOfUsefulInput)
    (h_many_reducedCost_lower_of_useful : ManyReducedCostLowerOfUsefulInput)
    (h_tangent_secondDiff_scaleR_powers_of_useful : TangentSecondDiffScaleRPowersOfUsefulInput)
    (h_measure_passageTime_lt_sub_scaleR : MeasurePassageTimeLtSubScaleRInput)
    (h_scaleR_growth : ScaleRGrowthInput)
    (h_measure_stripTime_gt_passageTime_add_le_of_useful :
      MeasureStripTimeGtPassageTimeAddLeOfUsefulInput)
    (h_exists_abs_deriv_slopeCost_le_of_useful : ExistsAbsDerivSlopeCostLeOfUsefulInput)
    (h_envelopeB_le_mul_scaleR : EnvelopeBLeMulScaleRInput)
    (h_measure_abs_passageTime_round_sub_gt_le_envelopeB :
      MeasureAbsPassageTimeRoundSubGtLeEnvelopeBInput) (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧
      (∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, N ≤ s → ∀ a a' x : ℤ, |a' - a| = s →
        (∀ᵐ ω ∂P, ∃ y : ℤ, regFlat μ t (deriv (slopeCost μ) t) a a' x ω =
            regStripCost μ t (deriv (slopeCost μ) t) a a' x y ω ∧
          regStripCost μ t (deriv (slopeCost μ) t) a a' x y ω ≠ ⊤) ∧
        Integrable (fun ω => (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal) P ∧
        c * scaleR μ s t ≤ ∫ ω, (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal ∂P ∧
        ENNReal.ofReal (c * scaleR μ s t ^ 2) ≤
          evariance (fun ω => (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal) P) ∧
      ∀ l : ℝ, 1 ≤ l → ∃ C : ℝ, 0 < C ∧
        ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, N ≤ s → ∀ a a' x : ℤ, |a' - a| = s →
          Integrable (fun ω => |(regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal| ^ l) P ∧
          ∫ ω, |(regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal| ^ l ∂P ≤
            C * scaleR μ s t ^ l := by
  have hW := hU.assumptionW
  obtain ⟨_, _, _, β, _, R, _, _, _, _, _, hβ, _, hR, _, hpower⟩ :=
    h_tangent_secondDiff_scaleR_powers_of_useful F hU P hP μ hμ
  obtain ⟨_, _, hmean⟩ := h_flat_mean_nonneg_posPart_le_of_useful F hU P hP μ hμ
  obtain ⟨m, M, hm, hM, hmany⟩ := h_many_reducedCost_lower_of_useful F hU P hP μ hμ
  obtain ⟨c, hc, N₀, _, hlower⟩ :=
    h_measure_passageTime_lt_sub_scaleR F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨g, hg, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨κ, hκ, hgap⟩ := h_exists_abs_deriv_slopeCost_le_of_useful F hU P hP μ hμ 2
  obtain ⟨L, hL, hstrip⟩ := h_measure_stripTime_gt_passageTime_add_le_of_useful F hU P hP μ hμ κ hκ
  obtain ⟨A, hA, henv⟩ := h_envelopeB_le_mul_scaleR F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨J, hJ, htail⟩ :=
    h_measure_abs_passageTime_round_sub_gt_le_envelopeB F hU P hP μ hμ
      (1 / 10) (by norm_num) (by norm_num) (5 / 4)
  have hcmp' (v : ℝ) : ∃ H : ℝ, 0 < H ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ n : ℕ, 2 ≤ n →
      P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ≥0∞) +
            ENNReal.ofReal (L * Real.log n ^ L) <
          stripTime 0 n ω 0 (vtx n (round ((n : ℝ) * t)))} ≤
        ENNReal.ofReal (H * (n : ℝ) ^ (-v)) := by
    obtain ⟨H, hH, hv⟩ := hstrip v
    refine ⟨H, hH, fun t ht n hn => ?_⟩
    simpa only [Int.zero_add, Int.cast_zero, sub_zero, show vtx 0 0 = 0 from rfl] using
      hv n hn 0 0 (round ((n : ℝ) * t)) (by
        rw [Int.cast_zero, sub_zero]
        exact hgap _ (positive_round_slope_bound t ht n hn))
  have hquarter (t : ℝ) (ht : |t| ≤ 5 / 4) (s : ℕ) (hs : 1 ≤ s) :
      g * (s : ℝ) ^ (1 / 4 : ℝ) ≤ scaleR μ s t :=
    (hgrowth t ht 1 s le_rfl (by exact_mod_cast hs)).2.2
  have hupper (t : ℝ) (ht : |t| ≤ 5 / 4) (n : ℕ) (hn : 1 ≤ n) (u : ℝ) (hu : 1 ≤ u) :
      P {ω | (J * A) * u ^ 2 * scaleR μ n t <
          |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
        ENNReal.ofReal (Real.exp (-u)) := by
    refine (measure_mono ?_).trans (htail t ht n hn u hu)
    intro ω hω
    change (J * A) * u ^ 2 * scaleR μ n t <
      |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t| at hω
    change J * u ^ 2 * envelopeB μ (1 / 10) 1 n t <
      |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|
    refine lt_of_le_of_lt ?_ hω
    calc
      _ ≤ (J * u ^ 2) * (A * scaleR μ n t) :=
        mul_le_mul_of_nonneg_left (henv t ht n (by exact_mod_cast hn)) (by positivity)
      _ = _ := by ring
  let b (t : ℝ) := deriv (slopeCost μ) t
  let X (t : ℝ) (n : ℕ) (ω : Config 1) := (regFlat μ t (b t) 0 n 0 ω).toReal
  have hX (t : ℝ) (n : ℕ) : Measurable (X t n) := (regFlat_measurable μ t (b t) 0 n 0).ereal_toReal
  have hwidth (t : ℝ) (ht : |t| ≤ 5 / 4) (a a' x : ℤ) (ha : 2 ≤ |a' - a|) :
      ∀ᵐ ω ∂P, ⊥ < regFlat μ t (b t) a a' x ω ∧
        ∃ y : ℤ, regFlat μ t (b t) a a' x ω = regStripCost μ t (b t) a a' x y ω ∧
          regStripCost μ t (b t) a a' x y ω ≠ ⊤ := by
    obtain ⟨_, ζ, _, _, hopt⟩ := double_flat_attained_integrable F hW P hP μ hμ t (b t) κ hκ
      (hgap t (ht.trans (by norm_num))) a a' x ha
    filter_upwards [hopt] with ω ⟨hbot, htop, he⟩
    exact ⟨hbot, ζ _, he, he ▸ htop.ne⟩
  have hfinite (t : ℝ) (ht : |t| ≤ 5 / 4) (s : ℕ) (hs : 2 ≤ s) :
      ∀ᵐ ω ∂P, regFlat μ t (b t) 0 s 0 ω ≠ ⊥ := by
    filter_upwards [hwidth t ht 0 s 0 (positive_width_cast s hs)] with ω hw
    exact hw.1.ne'
  obtain ⟨N, hN, hpos, hprob⟩ := positive_origin_trial_bounds F hU.exp_moment P hP μ
    g c (J * A) L hg hc (mul_pos hJ hA) hL N₀ hquarter hupper hlower hcmp' hfinite
  have hatt (t : ℝ) (ht : |t| ≤ 5 / 4) (s : ℕ) (hs : 2 ≤ s) :
      ∀ᵐ ω ∂P, ∃ y : ℤ, regFlat μ t (b t) 0 s 0 ω = regStripCost μ t (b t) 0 s 0 y ω := by
    filter_upwards [hwidth t ht 0 s 0 (positive_width_cast s hs)] with ω hw
    obtain ⟨y, hy, _⟩ := hw.2
    exact ⟨y, hy⟩
  have hneg := positive_origin_negative_moments F hW P hP μ m M hm hM
    (fun t ht s hs => (hmany t ht s hs 0 0).2) hatt
  have hq (s : ℕ) (hs : 2 ≤ s) (t : ℝ) : 0 < scaleR μ s t :=
    (Provider.scaleR_spec μ (by exact_mod_cast (show 0 < s by omega)) t).1
  have hnat (k : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, N ≤ s →
      Integrable (fun ω => |X t s ω| ^ k) P ∧
      (∫ ω, |X t s ω| ^ k ∂P) ≤ B * scaleR μ s t ^ k := by
    obtain ⟨C₁, hC₁, hp⟩ := hpos k
    obtain ⟨C₂, hC₂, hn⟩ := hneg k
    exact ⟨C₁ + C₂, add_pos hC₁ hC₂, fun t ht s hs =>
      positive_integral_abs_pow (hX t s) k hC₁.le hC₂.le (hq s (hN.trans hs) t).le
        (hp t ht s hs) (hn t ht s (hN.trans hs))⟩
  obtain ⟨B, hB, hnat₄⟩ := hnat 4
  let V := (c / 2) ^ 3
  have hV : 0 < V := by dsimp [V]; positivity
  have horigin (t : ℝ) (ht : |t| ≤ 5 / 4) (s : ℕ) (hs : N ≤ s) :
      MemLp (X t s) 4 P ∧
      (∫ ω, X t s ω ^ 4 ∂P) ≤ B * scaleR μ s t ^ 4 ∧
      V * scaleR μ s t ^ 2 ≤ variance (X t s) P ∧ 0 ≤ ∫ ω, X t s ω ∂P := by
    have hs₂ := hN.trans hs
    have hw : |(s : ℤ) - 0| = s := by simp only [sub_zero, abs_of_nonneg (Int.natCast_nonneg s)]
    obtain ⟨hi, h4⟩ := hnat₄ t ht s hs
    have hLp := regMean_memLp_four (hX t s).aemeasurable hi
    have hnonneg := (hmean t (ht.trans (by norm_num)) s hs₂ 0 s 0 hw).2.1
    have hv := regMean_variance_lower P (hX t s) (hLp.mono_exponent (by norm_num)) hnonneg
      (show 0 ≤ c / 2 by positivity)
      (mul_nonneg (by positivity : 0 ≤ c / 2) (hq s hs₂ t).le) (hprob t ht s hs)
    refine ⟨hLp, ?_, ?_, hnonneg⟩
    · simpa only [(show Even (4 : ℕ) by decide).pow_abs] using h4
    · convert hv using 1
      dsimp [V]
      ring
  obtain ⟨k, hk, c₀, hc₀, hcouple⟩ := regMean_exists_mean_lower_of_coupling B V R β hB hV hR hβ
  refine ⟨min c₀ V, lt_min hc₀ hV, N, hN, ?_, ?_⟩
  · intro t ht s hs a a' x hw
    have hs₂ := hN.trans hs
    have hs₁ : 1 ≤ s := by omega
    have hks : s ≤ s * k := Nat.le_mul_of_pos_right _ (zero_lt_one.trans_le hk)
    obtain ⟨hLs, hs4, hsvar, _⟩ := horigin t ht s hs
    obtain ⟨hLks, hks4, _, hksmean⟩ := horigin t ht (s * k) (hs.trans hks)
    obtain ⟨Y, _, _, hZind, _, hZlaw, _, hgreedy⟩ :=
      double_exists_greedy_strip_crossings F hW P hP μ hμ t (b t) κ hκ
        (hgap t (ht.trans (by norm_num))) s hs₂
    let inc (j : ℕ) (ω : Config 1) :=
      ((regStripCost μ t (b t) ((s : ℤ) * j) ((s : ℤ) * (j + 1))
        (Y j ω) (Y (j + 1) ω) ω).toReal, Y (j + 1) ω - Y j ω)
    let Z (j : ℕ) (ω : Config 1) := (inc j ω).1
    have hind : iIndepFun Z P := hZind.comp (fun _ => Prod.fst) (fun _ => measurable_fst)
    have hcomp : ∀ᵐ ω ∂P, X t (s * k) ω ≤ ∑ j ∈ Finset.range k, Z j ω := by
      filter_upwards [hgreedy] with ω hω
      simpa only [X, Nat.cast_mul] using (hω k hk).1
    have hratio := ((hpower t ht).2.2 s (s * k : ℕ) (by exact_mod_cast hs₁)
      (by exact_mod_cast hks)).2
    have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
    rw [Nat.cast_mul, show (s : ℝ) * k / s = k by field_simp] at hratio
    have hlower' := hcouple P (X t s) (X t (s * k)) Z _ _
      (hq s hs₂ t) (hq (s * k) (hs₂.trans hks) t) (by simpa only [Nat.cast_mul] using hratio)
      hLs hLks hZlaw hind hcomp hksmean hsvar hs4 hks4
    have hw₂ : 2 ≤ |a' - a| := by rw [hw]; exact_mod_cast hs₂
    have hopt := (hwidth t ht a a' x hw₂).mono fun _ hw => hw.2
    have hlaw := regMean_identDistrib_flat F P hP μ t (b t) a a' x (zero_lt_one.trans_le hs₁) hw
    have hi := (hmean t (ht.trans (by norm_num)) s hs₂ a a' x hw).1 1
    simp only [pow_one] at hi
    have hreal : Integrable (fun ω => (regFlat μ t (b t) a a' x ω).toReal) P :=
      (integrable_norm_iff (regFlat_measurable μ t (b t) a a'
      x).ereal_toReal.aestronglyMeasurable).mp
        (by simpa only [Real.norm_eq_abs] using hi)
    refine ⟨hopt, hreal, ?_, ?_⟩
    · rw [hlaw.integral_eq]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hq s hs₂ t).le).trans hlower'
    · rw [hlaw.evariance_eq, ← ofReal_variance (hLs.mono_exponent (by norm_num))]
      exact ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hsvar)
  · intro l hl
    obtain ⟨B', hB', hnat'⟩ := hnat ⌈l⌉₊
    refine ⟨1 + B', by positivity, ?_⟩
    intro t ht s hs a a' x hw
    obtain ⟨hi, hbound⟩ := hnat' t ht s hs
    obtain ⟨hil, hb⟩ := positive_integral_abs_rpow (hX t s) (zero_le_one.trans hl)
      (hq s (hN.trans hs) t) (Nat.le_ceil l) hi hbound
    have hs₀ : 0 < s := by have := hN.trans hs; omega
    have hlaw := (regMean_identDistrib_flat F P hP μ t (b t) a a' x hs₀ hw).comp
      (continuous_abs.measurable.pow_const l)
    exact ⟨hlaw.symm.integrable_snd hil, hlaw.integral_eq.trans_le hb⟩

/-- d:positive / d:mean (pl:2399–2403), first sentence, conditional on the published
flat mean, many-walk, scale, strip comparison, slope and passage-time inputs. -/
theorem flat_mean_variance_moments_of_useful_of_inputs
    (h_flat_mean_nonneg_posPart_le_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
    UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 7 / 4 → ∀ s : ℕ, 2 ≤ s → ∀ a a' x : ℤ, |a' - a| = s →
          (∀ k : ℕ, Integrable
            (fun ω => |(regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal| ^ k) P) ∧
          0 ≤ ∫ ω, (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal ∂P ∧
          ∫ ω, max 0 (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal ∂P ≤
            C * scaleR μ s t)
    (h_many_reducedCost_lower_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
    UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 1 ≤ s → ∀ a : ℤ, ∀ h : ℝ,
          (∀ k : ℝ, 1 ≤ k → k ≤ s →
            P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
                x.1 = a ∧ h ≤ x.2 0 ∧ (x.2 0 : ℝ) ≤ h + scaleW μ s t ∧ y.1 = a + s ∧
                reducedCost μ t (deriv (slopeCost μ) t) ω π <
                  c * |lineOffset t 0 (y - x)| / scaleR μ (s / k) t - C * k * scaleR μ (s / k) t} ≤
              ENNReal.ofReal (C * Real.exp (-(c * k)))) ∧
          (∀ v : ℝ, 1 ≤ v →
            P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
                x.1 = a ∧ h ≤ x.2 0 ∧ (x.2 0 : ℝ) ≤ h + scaleW μ s t ∧ y.1 = a + s ∧
                reducedCost μ t (deriv (slopeCost μ) t) ω π <
                  c * |lineOffset t 0 (y - x)| / scaleR μ s t - C * v * scaleR μ s t} ≤
              ENNReal.ofReal (C * Real.exp (-(c * v)))))
    (h_tangent_secondDiff_scaleR_powers_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ p₀ p₁ β₀ β₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 1 / 10 ≤ β₀ ∧ β₀ ≤ β₁ ∧ β₁ < 1 / 2 ∧
          0 < c ∧ 0 < C ∧ 0 < u₀ ∧
          ∀ t : ℝ, |t| ≤ 5 / 4 →
            (∀ u : ℝ, 0 < u → u ≤ u₀ →
              0 < secondDiff μ t u ∧
              c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) u ∧
              regTangent μ t (deriv (slopeCost μ) t) u ≤ C * secondDiff μ t u ∧
              c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) (-u) ∧
              regTangent μ t (deriv (slopeCost μ) t) (-u) ≤ C * secondDiff μ t u ∧
              c * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u))) ≤
                secondDiff μ t u ∧
              secondDiff μ t u ≤
                C * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u)))) ∧
            (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
              c * (v / u) ^ p₀ * secondDiff μ t u ≤ secondDiff μ t v ∧
              secondDiff μ t v ≤ C * (v / u) ^ p₁ * secondDiff μ t u) ∧
            (∀ r s : ℝ, 1 ≤ r → r ≤ s →
              c * (s / r) ^ β₀ * scaleR μ r t ≤ scaleR μ s t ∧
              scaleR μ s t ≤ C * (s / r) ^ β₁ * scaleR μ r t))
    (h_measure_passageTime_lt_sub_scaleR : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
        F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ K → ∀ n : ℕ, n₀ ≤ n →
          ENNReal.ofReal η ≤ P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
            n * slopeCost μ t - η * scaleR μ n t})
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
        F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
          c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_measure_stripTime_gt_passageTime_add_le_of_useful : ∀ (F : Measure ℝ≥0)
        [IsProbabilityMeasure F] (_hU : UsefulLaw F) (P : Measure (Config 1))
        [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (κ : ℝ) (_hκ : 0 < κ),
        ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, ∃ Cq : ℝ, 0 < Cq ∧ ∀ n : ℕ, 2 ≤ n → ∀ a i z : ℤ,
          |deriv (slopeCost μ) (((z : ℝ) - i) / n)| ≤ μ.val (pt2 0 1) - κ →
            P {ω | (passageTime ω (vtx a i) (vtx (a + n) z) : ℝ≥0∞) +
                  ENNReal.ofReal (C * Real.log n ^ C) <
                stripTime a (a + n) ω (vtx a i) (vtx (a + n) z)} ≤
              ENNReal.ofReal (Cq * (n : ℝ) ^ (-q)))
    (h_exists_abs_deriv_slopeCost_le_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ),
        ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, |t| ≤ T →
          |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - κ)
    (h_envelopeB_le_mul_scaleR : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hF : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ K → ∀ s : ℝ, 1 ≤ s →
          envelopeB μ (1 / 10) 1 s t ≤ C * scaleR μ s t)
    (h_measure_abs_passageTime_round_sub_gt_le_envelopeB : ∀ (F : Measure ℝ≥0)
        [IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure
        P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
        (_hρ' : ρ < 1 / 2) (K : ℝ),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ K → ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 1 ≤ x →
          P {ω | C * x ^ 2 * envelopeB μ ρ 1 n t <
              |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧
      (∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, N ≤ s → ∀ a a' x : ℤ, |a' - a| = s →
        (∀ᵐ ω ∂P, ∃ y : ℤ, regFlat μ t (deriv (slopeCost μ) t) a a' x ω =
            regStripCost μ t (deriv (slopeCost μ) t) a a' x y ω ∧
          regStripCost μ t (deriv (slopeCost μ) t) a a' x y ω ≠ ⊤) ∧
        Integrable (fun ω => (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal) P ∧
        c * scaleR μ s t ≤ ∫ ω, (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal ∂P ∧
        ENNReal.ofReal (c * scaleR μ s t ^ 2) ≤
          evariance (fun ω => (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal) P) ∧
      ∀ l : ℝ, 1 ≤ l → ∃ C : ℝ, 0 < C ∧
        ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, N ≤ s → ∀ a a' x : ℤ, |a' - a| = s →
          Integrable (fun ω => |(regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal| ^ l) P ∧
          ∫ ω, |(regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal| ^ l ∂P ≤
            C * scaleR μ s t ^ l :=
  flat_mean_variance_moments_of_useful_of_inputs_core h_flat_mean_nonneg_posPart_le_of_useful
    h_many_reducedCost_lower_of_useful h_tangent_secondDiff_scaleR_powers_of_useful
    h_measure_passageTime_lt_sub_scaleR h_scaleR_growth
    h_measure_stripTime_gt_passageTime_add_le_of_useful h_exists_abs_deriv_slopeCost_le_of_useful
    h_envelopeB_le_mul_scaleR h_measure_abs_passageTime_round_sub_gt_le_envelopeB F hU P hP μ hμ

end FPPCurvature
