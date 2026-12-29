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
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SecondDiff
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Curvature.Lower.Same.MeanError
import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Pin
import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Secant
import LeanPool.FPPFluctuations.Lattice.PowWidth.Regularity
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Ring
import LeanPool.FPPFluctuations.Curvature.Lower.Dual.Forward
import LeanPool.FPPFluctuations.Lattice.Symm
import LeanPool.FPPFluctuations.Lattice.Classical.Passage

/-! Convexity of the strip mean transfers the shape approximation to adjacent increments. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice

private theorem same_mean_increment
    (h_measure_stripTime_gt_passageTime_add_le_of_useful :
      ∀ (F : Measure ℝ≥0)
          [IsProbabilityMeasure F] (_hU : UsefulLaw F) (P : Measure (Config 1))
          [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P
            μ)
          (κ : ℝ) (_hκ : 0 < κ),
          ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, ∃ Cq : ℝ, 0 < Cq ∧ ∀ n : ℕ, 2 ≤ n → ∀ a i z : ℤ,
            |deriv (slopeCost μ) (((z : ℝ) - i) / n)| ≤ μ.val (pt2 0 1) - κ →
              P {ω | (passageTime ω (vtx a i) (vtx (a + n) z) : ℝ≥0∞) +
                    ENNReal.ofReal (C * Real.log n ^ C) <
                  stripTime a (a + n) ω (vtx a i) (vtx (a + n) z)} ≤
                ENNReal.ofReal (Cq * (n : ℝ) ^ (-q)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ y : ℤ,
      |deriv (slopeCost μ) ((y : ℝ) / n)| ≤ μ.val (pt2 0 1) - 3 * κ / 2 →
      |(∫ ω, powEndpointTime n ω 0 (y + 1) ∂P) - (∫ ω, powEndpointTime n ω 0 y ∂P) -
        deriv (slopeCost μ) ((y : ℝ) / n)| ≤ B * (n : ℝ) ^ (-1 / 16 : ℝ) := by
  obtain ⟨K, hK, hmean⟩ := same_mean_error_of_inputs
    h_measure_stripTime_gt_passageTime_add_le_of_useful F hU P hP μ hμ hC1 κ hκ
  obtain ⟨hd, H, hH, hHolder⟩ := pow_slopeCost_deriv_holder μ hC1
  obtain ⟨b, hb, hmF⟩ := hU.exp_moment
  have hF := integrable_coe_of_exp hb hmF
  let B := H * (2 : ℝ) ^ (1 / 4 : ℝ) + 2 * K
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp hn).eventually
    (eventually_le_nhds (show 0 < κ / (2 * (H * (2 : ℝ) ^ (1 / 4 : ℝ))) by positivity))
  filter_upwards [hmean, ht] with n hnmean hsmall
  intro y hy
  simp only [Function.comp_apply] at hsmall
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hnmean.1
  have hn₁ : (1 : ℝ) ≤ n := by linarith only [hn₂]
  have hn₀ := zero_lt_one.trans_le hn₁
  let A (y : ℤ) := ∫ ω, powEndpointTime n ω 0 y ∂P
  let m := ⌈(n : ℝ) ^ (3 / 4 : ℝ)⌉₊
  let D := (n : ℝ) ^ (-1 / 16 : ℝ)
  let J := H * (2 : ℝ) ^ (1 / 4 : ℝ) * D
  let E := K * (n : ℝ) ^ (2 / 3 : ℝ)
  have hmlo : (n : ℝ) ^ (3 / 4 : ℝ) ≤ m := Nat.le_ceil _
  have hmpos : 0 < m := by
    exact_mod_cast (Real.rpow_pos_of_pos hn₀ (3 / 4 : ℝ)).trans_le hmlo
  have hmhi : (m : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
    have hh := Nat.ceil_lt_add_one (Real.rpow_nonneg hn₀.le (3 / 4 : ℝ))
    linarith only [hh, Real.one_le_rpow hn₁ (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  have he : (n : ℝ) ^ (3 / 4 : ℝ) / n = (n : ℝ) ^ (-1 / 4 : ℝ) := by
    rw [← Real.rpow_sub_one hn₀.ne']
    congr 1
    norm_num
  have hmr := div_le_div_of_nonneg_right hmhi hn₀.le
  rw [mul_div_assoc, he] at hmr
  have hA : Monotone fun y => A (y + 1) - A y :=
    pow_mean_stripTime_convex F hF P hP hnmean.1
  have hder (z : ℝ) (hz : z ∈ Icc (((y : ℝ) - m) / n) (((y : ℝ) + m) / n)) :
      |deriv (slopeCost μ) z - deriv (slopeCost μ) ((y : ℝ) / n)| ≤ J := by
    have hdist : |z - (y : ℝ) / n| ≤ (m : ℝ) / n := by
      have hl := hz.1
      have hu := hz.2
      rw [sub_div] at hl
      rw [add_div] at hu
      exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
    refine (hHolder _ _).trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (hdist.trans hmr) (by norm_num)) hH.le).trans_eq ?_)
    dsimp [J, D]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg hn₀.le _),
      ← Real.rpow_mul hn₀.le, mul_assoc]
    norm_num
  have hJ : J ≤ κ / 2 := by
    have hh := (le_div_iff₀ (show 0 < 2 * (H * (2 : ℝ) ^ (1 / 4 : ℝ)) by positivity)).mp hsmall
    dsimp [J, D]
    nlinarith only [hh]
  have hband (z : ℝ) (hz : z ∈ Icc (((y : ℝ) - m) / n) (((y : ℝ) + m) / n)) :
      |deriv (slopeCost μ) z| ≤ μ.val (pt2 0 1) - κ := by
    have h := abs_sub_le (deriv (slopeCost μ) z) (deriv (slopeCost μ) ((y : ℝ) / n)) 0
    rw [sub_zero, sub_zero] at h
    linarith only [h, hder z hz, hJ, hy]
  have hlo := hnmean.2 (y - m) (by
    push_cast
    have hm₀ : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    exact hband _ ⟨le_rfl, div_le_div_of_nonneg_right (by linarith only [hm₀]) hn₀.le⟩)
  have hmid := hnmean.2 y (hy.trans (by linarith only [hκ]))
  have hhi := hnmean.2 (y + m) (by
    push_cast
    have hm₀ : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    exact hband _ ⟨div_le_div_of_nonneg_right (by linarith only [hm₀]) hn₀.le, le_rfl⟩)
  push_cast at hlo hhi
  have hsec := pow_endpoint_secant_error A hA (slopeCost μ) hd hn₀ y m hmpos hder hlo hmid hhi
  have hrat : 2 * E / m ≤ 2 * K * D := by
    calc
      _ ≤ (2 * E) / (n : ℝ) ^ (3 / 4 : ℝ) :=
        div_le_div_of_nonneg_left (by dsimp [E]; positivity) (Real.rpow_pos_of_pos hn₀ _) hmlo
      _ = 2 * K * (n : ℝ) ^ (-1 / 12 : ℝ) := by
        dsimp [E]
        rw [← mul_assoc, mul_div_assoc, ← Real.rpow_sub hn₀]
        norm_num
      _ ≤ 2 * K * D := by
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)) (by
          positivity)
  have hfinal := hsec.trans (add_le_add_right hrat J)
  dsimp only [A, J, B] at hfinal ⊢
  rw [add_mul]
  exact hfinal

private theorem same_bounded_on_finite_rectangle (f : ℕ → ℤ → ℝ) (N : ℕ) (M : ℤ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, n < N → ∀ y : ℤ, -M ≤ y → y ≤ M → f n y ≤ K := by
  let S : Finset (ℕ × ℤ) := Finset.range N ×ˢ Finset.Icc (-M) M
  let g (x : ℕ × ℤ) := max (f x.1 x.2) 0
  refine ⟨∑ x ∈ S, g x, Finset.sum_nonneg (fun x _ => le_max_right _ _), ?_⟩
  intro n hn y hy₁ hy₂
  have hm : (n, y) ∈ S := Finset.mem_product.mpr ⟨Finset.mem_range.mpr hn, Finset.mem_Icc.mpr ⟨hy₁,
    hy₂⟩⟩
  exact (le_max_left _ _).trans (Finset.single_le_sum
    (f := g) (fun x _ => le_max_right _ _) hm)

private theorem same_uniformize_mean_bounds (F : Measure ℝ≥0)
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (hF : Integrable (fun x : ℝ≥0 => (x : ℝ)) F)
    (μ : PtNorm 1) (κ : ℝ) (hκ : 0 < κ)
    (T : ℝ) (hT : 0 < T)
    (hslope : ∀ t : ℝ, |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - κ → |t| ≤ T)
    (B D : ℝ) (hB : 0 < B) (hD : 0 < D)
    (hmean : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ ∀ y : ℤ,
      |deriv (slopeCost μ) ((y : ℝ) / n)| ≤ μ.val (pt2 0 1) - κ →
      |(∫ ω, powEndpointTime n ω 0 y ∂P) - n * slopeCost μ ((y : ℝ) / n)| ≤
        B * (n : ℝ) ^ (2 / 3 : ℝ))
    (hinc : ∀ᶠ n : ℕ in atTop, ∀ y : ℤ,
      |deriv (slopeCost μ) ((y : ℝ) / n)| ≤ μ.val (pt2 0 1) - 3 * κ / 2 →
      |(∫ ω, powEndpointTime n ω 0 (y + 1) ∂P) - (∫ ω, powEndpointTime n ω 0 y ∂P) -
        deriv (slopeCost μ) ((y : ℝ) / n)| ≤ D * (n : ℝ) ^ (-1 / 16 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ y : ℤ,
      (|deriv (slopeCost μ) ((y : ℝ) / n)| ≤ μ.val (pt2 0 1) - κ →
        Integrable (fun ω => (stripTime 0 n ω (vtx 0 0) (vtx n y)).toReal) P ∧
        |(∫ ω, (stripTime 0 n ω (vtx 0 0) (vtx n y)).toReal ∂P) - n * slopeCost μ ((y : ℝ) / n)|
          ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3)) ∧
      (|deriv (slopeCost μ) ((y : ℝ) / n)| ≤ μ.val (pt2 0 1) - 3 * κ / 2 →
        |(∫ ω, (stripTime 0 n ω (vtx 0 0) (vtx n (y + 1))).toReal ∂P) -
            (∫ ω, (stripTime 0 n ω (vtx 0 0) (vtx n y)).toReal ∂P) -
            deriv (slopeCost μ) ((y : ℝ) / n)| ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 16)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmean.and hinc)
  let A (n : ℕ) (y : ℤ) := ∫ ω, powEndpointTime n ω 0 y ∂P
  let E (n : ℕ) (y : ℤ) := |A n y - n * slopeCost μ ((y : ℝ) / n)| /
    (n : ℝ) ^ (2 / 3 : ℝ)
  let J (n : ℕ) (y : ℤ) := |A n (y + 1) - A n y - deriv (slopeCost μ) ((y : ℝ) / n)| /
    (n : ℝ) ^ (-(1 : ℝ) / 16)
  let M : ℤ := ⌈T * N⌉
  obtain ⟨K, hK, hbound⟩ := same_bounded_on_finite_rectangle (fun n y => E n y + J n y) N M
  have hE (n : ℕ) (y : ℤ) : 0 ≤ E n y := by dsimp [E]; positivity
  have hJ (n : ℕ) (y : ℤ) : 0 ≤ J n y := by dsimp [J]; positivity
  refine ⟨B + D + K, by linarith only [hB, hD, hK], ?_⟩
  intro n hn y
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsmall (hnN : n < N)
      (hy : |deriv (slopeCost μ) ((y : ℝ) / n)| ≤ μ.val (pt2 0 1) - κ) :
      E n y + J n y ≤ K := by
    have h := hslope _ hy
    rw [abs_div, abs_of_pos hn₀, div_le_iff₀ hn₀] at h
    have hm : |(y : ℝ)| ≤ (M : ℝ) :=
      h.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hnN.le) hT.le).trans (Int.le_ceil _))
    exact hbound n hnN y (by exact_mod_cast (abs_le.mp hm).1) (by exact_mod_cast (abs_le.mp hm).2)
  constructor
  · intro hy
    refine ⟨pow_integrable_stripTime_toReal F hF P hP hn 0 y, ?_⟩
    change |A n y - n * slopeCost μ ((y : ℝ) / n)| ≤ _
    by_cases hnN : N ≤ n
    · exact ((hN n hnN).1.2 y hy).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hD, hK]) (by positivity))
    · have h := hsmall (lt_of_not_ge hnN) hy
      have hh : E n y ≤ B + D + K := by linarith only [h, hJ n y, hB, hD]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hn₀ _)).mp hh
  · intro hy
    change |A n (y + 1) - A n y - deriv (slopeCost μ) ((y : ℝ) / n)| ≤ _
    by_cases hnN : N ≤ n
    · exact ((hN n hnN).2 y hy).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hB, hK]) (by positivity))
    · have h := hsmall (lt_of_not_ge hnN) (hy.trans (by linarith only [hκ]))
      have hh : J n y ≤ B + D + K := by linarith only [h, hE n y, hB, hD]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hn₀ _)).mp hh

/-- The mean shape bound and adjacent mean differences in the derivative bands of p:mean
(pl:1589–1593). -/
theorem stripMean_bounds_of_useful_of_inputs
    (h_measure_stripTime_gt_passageTime_add_le_of_useful :
      ∀ (F : Measure ℝ≥0)
          [IsProbabilityMeasure F] (_hU : UsefulLaw F) (P : Measure (Config 1))
          [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P
          μ)
          (κ : ℝ) (_hκ : 0 < κ),
          ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, ∃ Cq : ℝ, 0 < Cq ∧ ∀ n : ℕ, 2 ≤ n → ∀ a i z : ℤ,
            |deriv (slopeCost μ) (((z : ℝ) - i) / n)| ≤ μ.val (pt2 0 1) - κ →
              P {ω | (passageTime ω (vtx a i) (vtx (a + n) z) : ℝ≥0∞) +
                    ENNReal.ofReal (C * Real.log n ^ C) <
                  stripTime a (a + n) ω (vtx a i) (vtx (a + n) z)} ≤
                ENNReal.ofReal (Cq * (n : ℝ) ^ (-q)))
    (h_secondDiff_le_rpow_and_isC1HolderOnCircle :
      ∀ (F : Measure ℝ≥0)
          [IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1))
          [IsProbabilityMeasure P]
          (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
          (_hε' : ε < 1 / 2),
          (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
            secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε)) ∧
          IsC1HolderOnCircle μ (1 / 2 - ε) ∧
          (∀ t : ℝ, DifferentiableAt ℝ (slopeCost μ) t) ∧
          ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
            |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ y : ℤ,
      (|deriv (slopeCost μ) ((y : ℝ) / n)| ≤ μ.val (pt2 0 1) - κ →
        Integrable (fun ω => (stripTime 0 n ω (vtx 0 0) (vtx n y)).toReal) P ∧
        |(∫ ω, (stripTime 0 n ω (vtx 0 0) (vtx n y)).toReal ∂P) - n * slopeCost μ ((y : ℝ) / n)|
          ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3)) ∧
      (|deriv (slopeCost μ) ((y : ℝ) / n)| ≤ μ.val (pt2 0 1) - 3 * κ / 2 →
        |(∫ ω, (stripTime 0 n ω (vtx 0 0) (vtx n (y + 1))).toReal ∂P) -
            (∫ ω, (stripTime 0 n ω (vtx 0 0) (vtx n y)).toReal ∂P) -
            deriv (slopeCost μ) ((y : ℝ) / n)| ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 16)) := by
  have hC1 : IsC1HolderOnCircle μ (1 / 4) := by
    simpa only [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num] using
      (h_secondDiff_le_rpow_and_isC1HolderOnCircle F hU P hP μ hμ (1 / 4)
        (by norm_num) (by norm_num)).2.1
  obtain ⟨B, hB, hmean⟩ := same_mean_error_of_inputs
    h_measure_stripTime_gt_passageTime_add_le_of_useful F hU P hP μ hμ hC1 κ hκ
  obtain ⟨D, hD, hinc⟩ := same_mean_increment
    h_measure_stripTime_gt_passageTime_add_le_of_useful F hU P hP μ hμ hC1 κ hκ
  obtain ⟨T, hT, hslope⟩ := exists_deriv_slopeCost_eq_bounded μ
    (by norm_num) hC1 (timeConstant_refl F P hP μ hμ) κ hκ
  obtain ⟨b, hb, hmF⟩ := hU.exp_moment
  have hF := integrable_coe_of_exp hb hmF
  exact same_uniformize_mean_bounds F P hP hF μ κ hκ T hT
    (fun t ht => (hslope _ ht).2 t rfl) B D hB hD hmean hinc

end FPPCurvature
