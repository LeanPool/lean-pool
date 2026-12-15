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
public import LeanPool.FPPFluctuations.Lattice.PowTree.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.PowTree.Scale
import LeanPool.FPPFluctuations.Lattice.PowTree.Tangent
import LeanPool.FPPFluctuations.Lattice.PowTree.PinGeometry
import LeanPool.FPPFluctuations.Lattice.PowTree.Terminal
import LeanPool.FPPFluctuations.Lattice.PowTree.Strip
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Real

/-! Fluctuation tails and the pin penalty on the intermediate terminal window. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

theorem powTree_exists_middle_bad_event
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) {C : ℝ} (hC : 0 < C)
    (htail : ∀ (n : ℕ), 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, 1 ≤ x →
      P {ω | C * x ^ 2 * envelopeB μ (1 / 10) 1 n ((y : ℝ) / n) <
        |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
          ENNReal.ofReal (Real.exp (-x))) :
    ∀ c₀ : ℝ, 0 < c₀ → ∃ N : ℕ, 2 ≤ N ∧ ∀ (n : ℕ), N ≤ n → ∀ t w lam : ℝ,
      |t| ≤ 3 / 2 → DifferentiableAt ℝ (slopeCost μ) t →
      (n : ℝ) ^ c₀ ≤ w → w ≤ n / 4 → Real.log n ^ (-4 : ℝ) ≤ lam →
      powErrorScale μ n t w ≤ Real.sqrt w → ∀ k : ℤ, |(k : ℝ)| ≤ w / 8 →
      ∃ B : Set (Config 1), MeasurableSet B ∧ P.real B ≤ (n : ℝ) ^ (-5 : ℝ) ∧
        ∀ ω ∉ B, ∀ a y : ℤ, |(a : ℝ) - n * t| ≤ w / 8 →
          w / 3 < |(y : ℝ) - k - n * t| → |(y : ℝ) - k - n * t| ≤ n / 4 →
          powTangent μ t (point (vtx n y) - point (vtx 0 k)) ≤
            (passageTime ω (vtx 0 k) (vtx n y) : ℝ) + lam * |(y : ℝ) - a| := by
  intro c₀ hc₀
  obtain ⟨K, hK, hshift⟩ := envelopeB_shift μ (ρ := 1 / 10) (by norm_num) (by norm_num)
  let A := 400 * C * K
  have hA : 0 < A := by dsimp [A]; positivity
  have hc : 0 < c₀ / 2 := half_pos hc₀
  have hs := ((isLittleO_log_rpow_rpow_atTop 6 hc).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (show 0 < 1 / (8 * A) by positivity)
  have hl := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hs.and hl)
  refine ⟨max N 2, le_max_right .., ?_⟩
  intro n hn t w lam ht hd hw hwn hlam hH k hk
  have hn₂ : 2 ≤ n := (le_max_right ..).trans hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  obtain ⟨hlog₆, hlog⟩ := hN n ((le_max_left ..).trans hn)
  let L := Real.log n
  have hL : 1 ≤ L := hlog
  have hL₀ := zero_lt_one.trans_le hL
  have hw₀ : 0 ≤ w := (Real.rpow_nonneg hn₀.le _).trans hw
  have hlam₀ : 0 ≤ lam := (Real.rpow_nonneg hL₀.le _).trans hlam
  let c := (k : ℝ) + n * t
  let I := Finset.Icc ⌈c - (n : ℝ) / 4⌉ ⌊c + (n : ℝ) / 4⌋
  let s (y : ℤ) := ((y : ℝ) - k) / n
  let D (y : ℤ) : Set (Config 1) := {ω |
    C * (10 * L) ^ 2 * envelopeB μ (1 / 10) 1 n (s y) <
      |(passageTime ω (vtx 0 k) (vtx n y) : ℝ) - n * slopeCost μ (s y)|}
  let B := ⋃ y ∈ I, D y
  have hI (y : ℤ) : y ∈ I ↔ |(y : ℝ) - k - n * t| ≤ n / 4 := by
    dsimp only [I]
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
    dsimp [c]
    constructor <;> intro ⟨hl, hr⟩ <;> constructor <;> linarith only [hl, hr]
  have hcard : (I.card : ℝ) ≤ n := (powTree_card_window_le _ _ (by positivity)).trans
    (by
      have h : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
      linarith only [h])
  have hD (y : ℤ) : MeasurableSet (D y) := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp
      (((continuous_subtype_val : Continuous ((↑) : ℝ≥0 → ℝ)).measurable.comp
        (measurable_passageTime (vtx 0 k) (vtx n y))).sub_const _))
  have hprob (y : ℤ) (hy : y ∈ I) : P (D y) ≤ ENNReal.ofReal ((n : ℝ) ^ (-10 : ℝ)) := by
    let j := y - k
    have hj : (j : ℝ) = y - k := Int.cast_sub ..
    have hj' : |(j : ℝ)| ≤ 2 * n := by
      have hh := abs_add_le ((y : ℝ) - k - n * t) ((n : ℝ) * t)
      rw [sub_add_cancel, abs_mul, abs_of_nonneg hn₀.le] at hh
      rw [hj]
      linarith only [hh, (hI y).mp hy, mul_le_mul_of_nonneg_left ht hn₀.le]
    have he : vtx n j + vtx 0 k = vtx n y := by
      apply Prod.ext
      · change (n : ℤ) + 0 = n
        omega
      · funext i
        change j + k = y
        dsimp [j]
        omega
    let S : Set ℝ := {z | C * (10 * L) ^ 2 * envelopeB μ (1 / 10) 1 n (s y) <
      |z - n * slopeCost μ (s y)|}
    have hS : MeasurableSet S := measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_id.sub_const _))
    change P {ω | (passageTime ω (vtx 0 k) (vtx n y) : ℝ) ∈ S} ≤ _
    rw [← he, powTree_measure_free_translate F P hP _ _ _ hS,
      Real.rpow_def_of_pos hn₀, show Real.log n * (-10 : ℝ) = -(10 * L) by dsimp [L]; ring]
    simpa only [S, mem_ofPred_eq, s, hj] using
      htail n (by omega) j hj' (10 * L) (by linarith only [hL])
  have hB : MeasurableSet B := MeasurableSet.iUnion fun y =>
    MeasurableSet.iUnion fun _ => hD y
  have hBprob : P B ≤ ENNReal.ofReal ((n : ℝ) ^ (-5 : ℝ)) := by
    have hp : (n : ℝ) * (n : ℝ) ^ (-10 : ℝ) ≤ (n : ℝ) ^ (-5 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn₀]
      exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
    calc
      _ ≤ ∑ y ∈ I, P (D y) := measure_biUnion_finset_le I D
      _ ≤ ∑ _y ∈ I, ENNReal.ofReal ((n : ℝ) ^ (-10 : ℝ)) := Finset.sum_le_sum hprob
      _ = ENNReal.ofReal ((I.card : ℝ) * (n : ℝ) ^ (-10 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans
        hp)
  refine ⟨B, hB, (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) (by positivity)).mp hBprob,
    ?_⟩
  intro ω hω a y ha hy hy'
  let d := |(y : ℝ) - k - n * t|
  let l := t - w / (2 * n)
  have hdraw : 0 < d := (div_nonneg hw₀ (by norm_num)).trans_lt hy
  have hnorm : (n : ℝ) * |s y - l| ≤ (5 / 2) * d := by
    have he : (n : ℝ) * (s y - l) = (y : ℝ) - k - n * t + w / 2 := by
      dsimp [s, l]
      field_simp
      ring
    rw [← show |(n : ℝ) * (s y - l)| = (n : ℝ) * |s y - l| by rw [abs_mul, abs_of_pos hn₀], he]
    refine (abs_add_le ..).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ w / 2)]
    change d + w / 2 ≤ _
    change w / 3 < d at hy
    linarith only [hy]
  have hB₀ : envelopeB μ (1 / 10) 1 n l ≤ Real.sqrt w :=
    (powTree_envelopes_le_error_scale μ (by omega) ht hw₀ hwn hd (Or.inl rfl)).trans hH
  have hBr : envelopeB μ (1 / 10) 1 n (s y) ≤ K * (4 * Real.sqrt d) := by
    have hh := hshift l (s y) 1 n zero_lt_one hn₁
    rw [one_mul] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
    have hw' : Real.sqrt w ≤ 2 * Real.sqrt d := by
      calc
        _ ≤ Real.sqrt (4 * d) := Real.sqrt_le_sqrt (by linarith only [hy, hdraw])
        _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hn' : Real.sqrt ((n : ℝ) * |s y - l|) ≤ 2 * Real.sqrt d := by
      calc
        _ ≤ Real.sqrt (4 * d) :=
          Real.sqrt_le_sqrt (hnorm.trans (by linarith only [hdraw]))
        _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    linarith only [hB₀, hw', hn']
  have hhlog : L ^ (6 : ℕ) ≤ (1 / (8 * A)) * (n : ℝ) ^ (c₀ / 2) := by
    change ‖L ^ (6 : ℝ)‖ ≤ _ at hlog₆
    rw [← show ((6 : ℕ) : ℝ) = 6 by norm_num, Real.rpow_natCast] at hlog₆
    simpa only [Function.comp_apply, Real.norm_of_nonneg (by positivity : 0 ≤ L ^ (6 : ℕ)),
      Real.norm_of_nonneg (Real.rpow_nonneg hn₀.le _)] using hlog₆
  have hroot : (n : ℝ) ^ (c₀ / 2) ≤ 2 * Real.sqrt d := by
    have he : (n : ℝ) ^ (c₀ / 2) = Real.sqrt ((n : ℝ) ^ c₀) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn₀.le, div_eq_mul_inv]
      norm_num
    rw [he]
    calc
      _ ≤ Real.sqrt (4 * d) :=
        Real.sqrt_le_sqrt (hw.trans (by linarith only [hy, hdraw]))
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hdet : A * L ^ (2 : ℕ) * Real.sqrt d ≤ lam * d / 4 := by
    have h := mul_le_mul_of_nonneg_left hhlog hA.le
    have ht' : A * (1 / (8 * A) * (n : ℝ) ^ (c₀ / 2)) =
        (n : ℝ) ^ (c₀ / 2) / 8 := by field_simp
    rw [ht'] at h
    have hx : A * L ^ (6 : ℕ) ≤ Real.sqrt d / 4 := by linarith only [h, hroot]
    have hLpow : L ^ (4 : ℕ) * lam ≥ 1 := by
      have hh := mul_le_mul_of_nonneg_left hlam (show 0 ≤ L ^ (4 : ℕ) by positivity)
      rw [← Real.rpow_natCast, ← Real.rpow_add hL₀,
        show ((4 : ℕ) : ℝ) + -4 = 0 by norm_num, Real.rpow_zero] at hh
      simpa only [Real.rpow_natCast] using hh
    apply (le_of_mul_le_mul_left _ (show 0 < L ^ (4 : ℕ) by positivity))
    calc
      _ = A * L ^ (6 : ℕ) * Real.sqrt d := by ring
      _ ≤ Real.sqrt d / 4 * Real.sqrt d := mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg _)
      _ = d / 4 := by nlinarith only [Real.sq_sqrt hdraw.le]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hLpow (show 0 ≤ d / 4 by positivity)
        nlinarith only [h]
  have hY := (hI y).mpr hy'
  have hgood : ω ∉ D y := fun h => hω (Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hY, h⟩⟩)
  have hcost : |(passageTime ω (vtx 0 k) (vtx n y) : ℝ) - n * slopeCost μ (s y)| ≤
      C * (10 * L) ^ 2 * envelopeB μ (1 / 10) 1 n (s y) := le_of_not_gt hgood
  have hpen := powTree_pin_penalty_ge k a y hlam₀ hk ha hy.le
  have hsupport := mul_le_mul_of_nonneg_left (powTree_slope_support μ hd (s y)) hn₀.le
  rw [powTree_point_vtx_sub, powTree_tangent_pt2]
  simp only [Int.cast_natCast, Int.cast_zero, sub_zero]
  have hdisp : (n : ℝ) * (s y - t) = (y : ℝ) - k - t * n := by dsimp [s]; field_simp
  rw [mul_add, mul_left_comm _ (deriv (slopeCost μ) t), hdisp] at hsupport
  have hcut := mul_le_mul_of_nonneg_left hBr (show 0 ≤ C * (10 * L) ^ 2 by positivity)
  have hcut' : C * (10 * L) ^ 2 * (K * (4 * Real.sqrt d)) = A * L ^ (2 : ℕ) * Real.sqrt d := by
    dsimp [A]
    ring
  rw [hcut'] at hcut
  change lam * d / 4 ≤ _ at hpen
  linarith only [hsupport, (abs_le.mp hcost).1, hcut, hdet, hpen]

end FPPLattice
