/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import Mathlib.Algebra.Order.Round
public import Mathlib.Probability.Moments.Variance
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Curv
import LeanPool.FPPFluctuations.Lattice.IntMoments
import LeanPool.FPPFluctuations.Lattice.IntPowerScale
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Assembly of the intrinsic fluctuation bounds

The envelope comparison transfers the rounded tail to the intrinsic scale.
The negative deviation gives a variance lower bound once the intrinsic scale
absorbs the rounding error in the lower bound for the mean
(`intrinsic.tex`, lines 620–624).
-/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

private theorem intMain_rounded_shape_error (μ : PtNorm 1) (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n : ℝ) * slopeCost μ t - μ.val (pt2 0 1) / 2 ≤
      μ.val (point (vtx n (round ((n : ℝ) * t)))) := by
  let y := round ((n : ℝ) * t)
  let s : ℝ := (y : ℝ) / n
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  have hround : (n : ℝ) * |t - s| ≤ 1 / 2 := by
    have hmul : (n : ℝ) * (t - s) = n * t - y := by
      dsimp [s]
      rw [mul_sub, mul_div_cancel₀ _ hnpos.ne']
    rw [← abs_of_pos hnpos, ← abs_mul, hmul]
    exact abs_sub_round _
  have hdiff : (n : ℝ) * (slopeCost μ t - slopeCost μ s) ≤ μ.val (pt2 0 1) / 2 := by
    calc
      _ ≤ n * (μ.val (pt2 0 1) * |t - s|) :=
        mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (abs_slopeCost_sub_le μ t s)) hnpos.le
      _ = μ.val (pt2 0 1) * (n * |t - s|) := by ring
      _ ≤ μ.val (pt2 0 1) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hround (apply_nonneg _ _)
      _ = _ := by ring
  rw [norm_point_vtx_eq_mul_slopeCost μ n hn y]
  change (n : ℝ) * slopeCost μ t - μ.val (pt2 0 1) / 2 ≤ n * slopeCost μ s
  rw [mul_sub] at hdiff
  linarith only [hdiff]

/-- The intrinsic fluctuation estimates, conditional on the rounded form of
the scales tail and the second-difference estimate from Theorem B. -/
theorem int_passageTime_scaleR_bounds_of_envelope_comparison_of_negative_deviation_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_assumptionW : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F), AssumptionW 1 F)
    (h_measure_abs_passageTime_round_sub_gt_le_envelopeB_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0)
        [_instF : IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F) (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
        (_hρ' : ρ < 1 / 2),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 1 ≤ x →
          P {ω | C * x ^ 2 * envelopeB μ ρ 1 n t <
              |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (h_secondDiff_le_rpow_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F) (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
          secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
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
  obtain ⟨A, hA, htail⟩ :=
    h_measure_abs_passageTime_round_sub_gt_le_envelopeB_of_atom_lt_half
      F hexp hatom P hP μ hμ (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨B, hB, hcompare⟩ := hcompare
  obtain ⟨η, hη, nNeg, hnNeg, hnegative⟩ := hnegative
  obtain ⟨M, hM, hmoments⟩ := int_memLp_evariance_of_tail_uniform
  obtain ⟨b, hb, hsecond⟩ :=
    h_secondDiff_le_rpow_of_atom_lt_half
      F hexp hatom P hP μ hμ (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨k, hk, hgrowth⟩ :=
    int_scaleR_growth_ge_of_secondDiff_le μ (p := (3 : ℝ) / 2 - 1 / 4)
      (by norm_num) hb zero_lt_one (fun t ht => hsecond t (ht.trans (by norm_num)))
  have hgrowth' (t : ℝ) (ht : |t| ≤ 1) (s : ℝ) (hs : 1 ≤ s) :
      k * s ^ (1 / 6 : ℝ) ≤ scaleR μ s t := by
    have h := hgrowth t ht s hs
    rwa [show (((3 : ℝ) / 2 - 1 / 4) - 1) / (2 * (3 / 2 - 1 / 4) - 1) =
      1 / 6 by norm_num] at h
  let D := μ.val (pt2 0 1) / 2
  obtain ⟨nRound, hnRound⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (D / (η / 2 * k)))
  obtain ⟨_, _, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F
    (h_assumptionW F hexp hatom)
  let K := A * B
  have hK : 0 < K := mul_pos hA hB
  let C := max K (M * K)
  let c := min η (Real.sqrt η * (η / 2))
  have hc : 0 < c := lt_min hη (mul_pos (Real.sqrt_pos.2 hη) (half_pos hη))
  have hcη : c ≤ η := min_le_left _ _
  refine ⟨c, C, hc, hK.trans_le (le_max_left _ _), max nNeg nRound, ?_⟩
  intro t ht n hn
  have hn₁ : 1 ≤ n := hnNeg.trans ((le_max_left _ _).trans hn)
  have hnReal : 1 ≤ (n : ℝ) := by exact_mod_cast hn₁
  let y := round ((n : ℝ) * t)
  let T (ω : Config 1) : ℝ := passageTime ω 0 (vtx n y)
  let a := (n : ℝ) * slopeCost μ t
  let R := scaleR μ n t
  have hRlower : k * (n : ℝ) ^ (1 / 6 : ℝ) ≤ R := hgrowth' t ht n hnReal
  have hR : 0 < R :=
    (mul_pos hk (Real.rpow_pos_of_pos (zero_lt_one.trans_le hnReal) _)).trans_le hRlower
  have htailR (x : ℝ) (hx : 1 ≤ x) :
      P {ω | x ^ 2 * (K * R) < |T ω - a|} ≤ ENNReal.ofReal (Real.exp (-x)) := by
    have hthreshold : A * x ^ 2 * envelopeB μ (1 / 10) 1 n t ≤ x ^ 2 * (K * R) := by
      calc
        _ ≤ A * x ^ 2 * (B * R) :=
          mul_le_mul_of_nonneg_left (hcompare t ht n hnReal) (mul_nonneg hA.le (sq_nonneg _))
        _ = _ := by dsimp [K]; ring
    exact (measure_mono (fun _ hw => hthreshold.trans_lt hw)).trans
      (htail t (ht.trans (by norm_num)) n hn₁ x hx)
  obtain ⟨hLp, hvarUpper⟩ := hmoments P (T := T)
    (measurable_passageTime_real 0 (vtx n y)) a (K * R) (mul_pos hK hR) htailR
  have hvarUpper' : evariance T P ≤ ENNReal.ofReal ((C * R) ^ 2) := by
    refine hvarUpper.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← mul_assoc]
    exact pow_le_pow_left₀ (mul_nonneg (mul_pos hM hK).le hR.le)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le) 2
  have hv : (0 : Vertex 1) ≠ vtx n y := by
    intro heq
    have hzero := congrArg Prod.fst heq
    change (0 : ℤ) = n at hzero
    exact (by exact_mod_cast (Nat.succ_le_iff.mp hn₁).ne' : (n : ℤ) ≠ 0) hzero.symm
  have hmeanLower : a - D ≤ ∫ ω, T ω ∂P := by
    have h := (hmean P hP μ hμ 0 (vtx n y) hv).1
    rw [point_zero, sub_zero] at h
    exact (intMain_rounded_shape_error μ n hn₁ t).trans h
  have hround : D ≤ η / 2 * R := by
    have h := (div_le_iff₀ (mul_pos (half_pos hη) hk)).1
      (hnRound n ((le_max_right _ _).trans hn))
    calc
      D ≤ (n : ℝ) ^ (1 / 6 : ℝ) * (η / 2 * k) := h
      _ = η / 2 * (k * (n : ℝ) ^ (1 / 6 : ℝ)) := by ring
      _ ≤ η / 2 * R := mul_le_mul_of_nonneg_left hRlower (half_pos hη).le
  have hneg : ENNReal.ofReal η ≤ P {ω | T ω < a - η * R} :=
    hnegative t ht n ((le_max_left _ _).trans hn)
  have hnegMean : ENNReal.ofReal η ≤ P {ω | T ω < (a - D) - η / 2 * R} := by
    refine hneg.trans (measure_mono fun ω hw => ?_)
    change T ω < a - η * R at hw
    change T ω < a - D - η / 2 * R
    exact hw.trans_le (by linarith only [hround])
  have hvarLower := int_evariance_ge_of_lower_deviation P hLp
    (mul_pos (half_pos hη) hR) hη hmeanLower hnegMean
  have hvarLower' : ENNReal.ofReal ((c * R) ^ 2) ≤ evariance T P := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hvarLower
    calc
      (c * R) ^ 2 ≤ ((Real.sqrt η * (η / 2)) * R) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hc.le hR.le)
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le) 2
      _ = η * (η / 2 * R) ^ 2 := by
        rw [mul_assoc, mul_pow, Real.sq_sqrt hη.le]
  refine ⟨hLp.aemeasurable, hvarLower', hvarUpper', ?_, ?_⟩
  · intro x hx
    have hthreshold : x ^ 2 * (K * R) ≤ C * x ^ 2 * R := by
      rw [← mul_assoc, mul_comm (x ^ 2)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hR.le
    exact (measure_mono (fun _ hw => hthreshold.trans_lt hw)).trans (htailR x hx)
  · refine (ENNReal.ofReal_le_ofReal hcη).trans (hneg.trans (measure_mono ?_))
    intro ω hw
    change T ω < a - η * R at hw
    change T ω < a - c * R
    exact hw.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_right hcη hR.le) a)

end FPPLattice
