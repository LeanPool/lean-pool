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
import LeanPool.FPPFluctuations.Curvature.Natural.Small.Variance
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Growth
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Scale
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Symmetry
import LeanPool.FPPFluctuations.Curvature.Upper.Scales.Bounds
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.ScPair.Symmetry
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.Symm
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Passage-time estimates on bounded slope charts
-/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators
open CurvatureVariance FPPLattice

private theorem swap_rounding_error {n : ℕ} (hn : 0 < (n : ℝ)) (t : ℝ) :
    let y := round ((n : ℝ) * t)
    (n : ℝ) * |(y : ℝ) / n - t| ≤ 1 / 2 := by
  dsimp only
  rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, mul_sub, mul_div_cancel₀ _ hn.ne']
  exact (abs_sub_comm ..).trans_le (abs_sub_round _)

private theorem swap_center_error {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) {t : ℝ} (ht : 1 < |t|) {n : ℕ} (hn : 1 ≤ n) :
    let m := (round ((n : ℝ) * t)).natAbs
    |(n : ℝ) * slopeCost μ t - (m : ℝ) * slopeCost μ ((n : ℝ) / m)| ≤ μ.val (pt2 0 1) / 2 := by
  dsimp only
  let y := round ((n : ℝ) * t)
  let m := y.natAbs
  have hm : 1 ≤ m := hn.trans (swap_rounding_length hn ht).1
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast zero_lt_one.trans_le hn
  have hcenter := scPair_center_swap μ (timeConstant_swap F P hP μ hμ)
    (timeConstant_refl F P hP μ hμ) n y hn hm
  change |(n : ℝ) * slopeCost μ t - (m : ℝ) * slopeCost μ ((n : ℝ) / m)| ≤ _
  rw [← hcenter, ← mul_sub, abs_mul, abs_of_pos hn₀]
  calc
    _ ≤ (n : ℝ) * (μ.val (pt2 0 1) * |t - (y : ℝ) / n|) :=
      mul_le_mul_of_nonneg_left (abs_slopeCost_sub_le μ t ((y : ℝ) / n)) hn₀.le
    _ = μ.val (pt2 0 1) * ((n : ℝ) * |(y : ℝ) / n - t|) := by rw [abs_sub_comm t]; ring
    _ ≤ μ.val (pt2 0 1) * (1 / 2) :=
      mul_le_mul_of_nonneg_left (swap_rounding_error hn₀ t) (apply_nonneg _ _)
    _ = _ := by ring

/-- The negative deviation transfers to a bounded slope chart (pl:1817–1820, 2237). -/
theorem measure_passageTime_lt_sub_scaleR_of_inputs
    (h_int_negative_deviation_of_useful :
      ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F]
            (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
            (_hU : UsefulLaw F)
            (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
            (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
              ENNReal.ofReal c ≤ P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
                n * slopeCost μ t - c * scaleR μ n t})
    (h_int_envelope_le_scaleR_of_useful :
      ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F]
            (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
            (_hU : UsefulLaw F)
            (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
            (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
              envelopeB μ (1 / 10) 1 s t ≤
                C * scaleR μ s t)
    (h_le_mul_scaleR_mul_envelopeB_pow_three :
      ∀ (F : Measure ℝ≥0)
            [_instF : IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1)) [_instP
              : IsProbabilityMeasure P]
            (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
            (_hρ' : ρ < 1 / 3),
        ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, |t| ≤ 1 →
              (n : ℝ) ≤ C * scaleR μ n t * envelopeB μ ρ 1 n t ^ 3)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 1 ≤ K) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ K → ∀ n : ℕ, n₀ ≤ n →
      ENNReal.ofReal η ≤ P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
        n * slopeCost μ t - η * scaleR μ n t} := by
  obtain ⟨η₁, hη₁, n₁, hn₁, hnegative⟩ :=
    h_int_negative_deviation_of_useful F hF.exp_moment hF P hP μ hμ
  obtain ⟨C, hC, hswap⟩ := scaleR_swap_comparable F P hP μ hμ K hK
  obtain ⟨c, hc, hgrowth⟩ := scaleR_growth_of_inputs h_int_envelope_le_scaleR_of_useful
    h_le_mul_scaleR_mul_envelopeB_pow_three F hF P hP μ hμ K hK
  have hC₀ := zero_lt_one.trans_le hC
  let η := (η₁ / 2) / C
  have hη : 0 < η := div_pos (half_pos hη₁) hC₀
  have hηC : η * C = η₁ / 2 := div_mul_cancel₀ _ hC₀.ne'
  have hηle : η ≤ η₁ := calc
    η ≤ η * C := le_mul_of_one_le_right hη.le hC
    _ = η₁ / 2 := hηC
    _ ≤ η₁ := half_le_self hη₁.le
  let D := μ.val (pt2 0 1) / 2
  have hcη : 0 < (η₁ / 2) * c := mul_pos (half_pos hη₁) hc
  have htend : Tendsto (fun s : ℝ => s ^ (1 / 4 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (htend.eventually (eventually_ge_atTop (D / ((η₁ / 2) * c))))
  refine ⟨η, hη, max n₁ ⌈N⌉₊, hn₁.trans (le_max_left ..), ?_⟩
  intro t ht n hn
  have hn' := (le_max_left n₁ ⌈N⌉₊).trans hn
  have hn0 := hn₁.trans hn'
  have hnR : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans_le hn0
  by_cases ht₁ : |t| ≤ 1
  · refine (ENNReal.ofReal_le_ofReal hηle).trans ((hnegative t ht₁ n hn').trans (measure_mono ?_))
    intro ω hω
    exact hω.trans_le (sub_le_sub_left
      (mul_le_mul_of_nonneg_right hηle (Provider.scaleR_spec μ hnR t).1.le) _)
  · have ht₁' := lt_of_not_ge ht₁
    let m := (round ((n : ℝ) * t)).natAbs
    let u := (n : ℝ) / m
    obtain ⟨hnm, hu, _, hlaw⟩ := swap_unit_chart F P hP ht₁' hn0
    have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hn0.trans hnm
    have hmN : N ≤ (m : ℝ) := (Nat.le_ceil N).trans
      (Nat.cast_le.mpr (((le_max_right n₁ ⌈N⌉₊).trans hn).trans hnm))
    have hsmall : η * scaleR μ n t ≤ (η₁ / 2) * scaleR μ m u := calc
      _ ≤ η * (C * scaleR μ m u) := mul_le_mul_of_nonneg_left (hswap t ht₁' ht n hn0).2 hη.le
      _ = _ := by rw [← mul_assoc, hηC]
    have herror : D ≤ (η₁ / 2) * scaleR μ m u := calc
      _ ≤ (m : ℝ) ^ (1 / 4 : ℝ) * ((η₁ / 2) * c) := (div_le_iff₀ hcη).mp (hN m hmN)
      _ = (η₁ / 2) * (c * (m : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hgrowth u (hu.trans hK) m m hm₁ le_rfl).2.2 (half_pos
        hη₁).le
    have hcenter : (m : ℝ) * slopeCost μ u - n * slopeCost μ t ≤ D :=
      (le_abs_self _).trans ((abs_sub_comm ..).trans_le (swap_center_error hP μ hμ ht₁' hn0))
    let b := (n : ℝ) * slopeCost μ t - η * scaleR μ n t
    change ENNReal.ofReal η ≤ P ((fun ω =>
      (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) ⁻¹' Iio b)
    rw [hlaw.measure_mem_eq measurableSet_Iio]
    refine (ENNReal.ofReal_le_ofReal hηle).trans
      ((hnegative u hu m (hn'.trans hnm)).trans (measure_mono ?_))
    intro ω hω
    change (passageTime ω 0 (vtx m (round ((m : ℝ) * u))) : ℝ) <
      (m : ℝ) * slopeCost μ u - η₁ * scaleR μ m u at hω
    change (passageTime ω 0 (vtx m (round ((m : ℝ) * u))) : ℝ) < b
    dsimp only [b]
    linarith only [hω, hsmall, herror, hcenter]

/-- Variance is comparable to the squared intrinsic scale (pl:1813–1816, 2237). -/
theorem evariance_passageTime_scaleR_bounds_of_inputs
    (h_passageTime_moments_le_envelopeB :
      ∀ (F : Measure ℝ≥0)
            [_instF : IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1)) [_instP
              : IsProbabilityMeasure P]
            (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
            (_hρ' : ρ < 1 / 2) (K : ℝ),
        ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ K * n →
              MemLp (fun ω => (passageTime ω 0 (vtx n y) : ℝ)) 2 P ∧
              (∫ ω, |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)| ∂P) ≤
                  C * envelopeB μ ρ 1 n ((y : ℝ) / n) ∧
              evariance (fun ω => (passageTime ω 0 (vtx n y) : ℝ)) P ≤
                  ENNReal.ofReal ((C * envelopeB μ ρ 1 n ((y : ℝ) / n)) ^ 2))
    (h_int_envelope_le_scaleR_of_useful :
      ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F]
            (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
            (_hU : UsefulLaw F)
            (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
            (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
              envelopeB μ (1 / 10) 1 s t ≤
                C * scaleR μ s t)
    (h_int_passageTime_scaleR_bounds_of_useful :
      ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F]
            (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
            (_hU : UsefulLaw F) (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P]
            (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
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
                    n * slopeCost μ t - c * scaleR μ n t})
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 1 ≤ K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ K → ∀ n : ℕ, 1 ≤ n →
      MemLp (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) 2 P ∧
      ENNReal.ofReal ((c * scaleR μ n t) ^ 2) ≤
          evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
      evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ≤
          ENNReal.ofReal ((C * scaleR μ n t) ^ 2) := by
  have hρ : (0 : ℝ) < 1 / 10 := by norm_num
  have hρ' : (1 / 10 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨M, hM, hmoments⟩ :=
    h_passageTime_moments_le_envelopeB F hF P hP μ hμ (1 / 10) hρ hρ' (K + 1)
  obtain ⟨B, hB, hcompare⟩ :=
    envelopeB_le_mul_scaleR_of_inputs h_int_envelope_le_scaleR_of_useful F hF P hP μ hμ K hK
  obtain ⟨b, _, hb, _, hBlower⟩ := envelopeB_bounds_of_abs_le μ hρ hρ' K
  obtain ⟨S, hS, hshift⟩ := envelopeB_shift μ hρ hρ'.le
  obtain ⟨L, hL, hswap⟩ := scaleR_swap_comparable F P hP μ hμ K hK
  obtain ⟨c₁, _, hc₁, _, n₀, hunit⟩ :=
    h_int_passageTime_scaleR_bounds_of_useful F hF.exp_moment hF P hP μ hμ
  obtain ⟨c₀, hc₀, hsmall⟩ := evariance_passageTime_scaleR_lower_of_lt F hF P hP μ hμ K hK n₀
  have hL₀ := zero_lt_one.trans_le hL
  let c := min c₀ (c₁ / L)
  let C := M * (S * (1 + b⁻¹) * B)
  have hc : 0 < c := lt_min hc₀ (div_pos hc₁ hL₀)
  have hcL : c * L ≤ c₁ := (le_div_iff₀ hL₀).1 (min_le_right ..)
  have hcunit : c ≤ c₁ := (le_mul_of_one_le_right hc.le hL).trans hcL
  refine ⟨c, C, hc, by dsimp [C]; positivity, ?_⟩
  intro t ht n hn
  let y := round ((n : ℝ) * t)
  let u := (y : ℝ) / n
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hnR
  have hR := (Provider.scaleR_spec μ hn₀ t).1
  have hy : |(y : ℝ)| ≤ (K + 1) * n := calc
    _ ≤ |(y : ℝ) - n * t| + |(n : ℝ) * t| := by
      simpa only [sub_add_cancel] using abs_add_le ((y : ℝ) - n * t) ((n : ℝ) * t)
    _ ≤ 1 / 2 + (n : ℝ) * K := by
      rw [abs_mul, abs_of_pos hn₀]
      exact add_le_add ((abs_sub_comm ..).trans_le (abs_sub_round _)) (mul_le_mul_of_nonneg_left ht
        hn₀.le)
    _ ≤ _ := by linarith only [hnR]
  obtain ⟨hLp, _, hvar⟩ := hmoments n hn y hy
  refine ⟨hLp, ?_, ?_⟩
  · by_cases h : n < n₀
    · exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg hc.le hR.le)
        (mul_le_mul_of_nonneg_right (min_le_left ..) hR.le) 2)).trans (hsmall t ht n hn h)
    · have hlong := le_of_not_gt h
      by_cases ht₁ : |t| ≤ 1
      · exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg hc.le hR.le)
          (mul_le_mul_of_nonneg_right hcunit hR.le) 2)).trans (hunit t ht₁ n hlong).2.1
      · have ht₁' := lt_of_not_ge ht₁
        let m := y.natAbs
        let v := (n : ℝ) / m
        obtain ⟨hnm, hv, _, hlaw⟩ := swap_unit_chart F P hP ht₁' hn
        have hm₀ : 0 < (m : ℝ) := by exact_mod_cast zero_lt_one.trans_le (hn.trans hnm)
        have hRm := (Provider.scaleR_spec μ hm₀ v).1
        have hlower : c * scaleR μ n t ≤ c₁ * scaleR μ m v := calc
          _ ≤ c * (L * scaleR μ m v) :=
            mul_le_mul_of_nonneg_left (hswap t ht₁' ht n hn).2 hc.le
          _ = (c * L) * scaleR μ m v := (mul_assoc ..).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right hcL hRm.le
        rw [hlaw.evariance_eq]
        exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg hc.le hR.le)
          hlower 2)).trans (hunit v hv m (hlong.trans hnm)).2.1
  · have hround : Real.sqrt ((n : ℝ) * |u - t|) ≤ 1 :=
      (Real.sqrt_le_sqrt ((swap_rounding_error hn₀ t).trans (by norm_num))).trans_eq Real.sqrt_one
    have hbase : b ≤ envelopeB μ (1 / 10) 1 n t := calc
      b ≤ b * (n : ℝ) ^ (1 / 10 : ℝ) :=
        le_mul_of_one_le_right hb.le (Real.one_le_rpow hnR hρ.le)
      _ ≤ _ := by simpa only [one_pow, mul_one] using (hBlower t ht 1 n le_rfl hnR).1
    have hinv : 1 ≤ b⁻¹ * envelopeB μ (1 / 10) 1 n t := by
      simpa only [inv_mul_cancel₀ hb.ne'] using mul_le_mul_of_nonneg_left hbase (inv_nonneg.mpr
        hb.le)
    have henv := hshift t u 1 n zero_lt_one hnR
    rw [one_mul] at henv
    have hBu : 0 ≤ envelopeB μ (1 / 10) 1 n u := by
      have h := scaleRA_le_envelopeB μ hρ zero_lt_one hnR u
      rw [scaleRA_one] at h
      exact (Provider.scaleR_spec μ hn₀ u).1.le.trans h
    refine hvar.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg hM.le hBu) ?_ 2))
    rw [show C * scaleR μ n t = M * ((S * (1 + b⁻¹) * B) * scaleR μ n t) from
      (mul_assoc ..)]
    apply mul_le_mul_of_nonneg_left _ hM.le
    calc
      envelopeB μ (1 / 10) 1 n u ≤ S * (envelopeB μ (1 / 10) 1 n t + Real.sqrt ((n : ℝ) * |u - t|))
        := henv
      _ ≤ S * (envelopeB μ (1 / 10) 1 n t + b⁻¹ * envelopeB μ (1 / 10) 1 n t) :=
        mul_le_mul_of_nonneg_left (add_le_add_right (hround.trans hinv) _) hS.le
      _ = (S * (1 + b⁻¹)) * envelopeB μ (1 / 10) 1 n t := by ring
      _ ≤ (S * (1 + b⁻¹)) * (B * scaleR μ n t) :=
        mul_le_mul_of_nonneg_left (hcompare t ht n hnR) (by positivity)
      _ = _ := by ring

end FPPCurvature
