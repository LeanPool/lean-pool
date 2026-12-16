/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Pin
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Mean
import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Secant
import LeanPool.FPPFluctuations.Lattice.PowWidth.Regularity
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Ring

/-! Convexity of the strip mean transfers the shape approximation to adjacent increments. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem pow_endpoint_mean_increment (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (hC1 : IsC1HolderOnCircle μ (1 / 4)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ y : ℤ, |(y : ℝ)| ≤ (8 / 5 : ℝ) * n →
      |(∫ ω, powEndpointTime n ω 0 (y + 1) ∂P) - (∫ ω, powEndpointTime n ω 0 y ∂P) -
        deriv (slopeCost μ) ((y : ℝ) / n)| ≤ B * (n : ℝ) ^ (-1 / 16 : ℝ) := by
  obtain ⟨K, hK, hmean⟩ := pow_endpoint_mean_error F hexp hatom P hP μ hμ hC1
  obtain ⟨hd, H, hH, hHolder⟩ := pow_slopeCost_deriv_holder μ hC1
  obtain ⟨b, hb, hmF⟩ := hexp
  have hF := integrable_coe_of_exp hb hmF
  let B := H * (2 : ℝ) ^ (1 / 4 : ℝ) + 2 * K
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hn).eventually
    (eventually_le_nhds (show (0 : ℝ) < 1 / 5 by norm_num))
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
  have hm₀ : (m : ℝ) ≤ (2 / 5 : ℝ) * n := by
    apply (div_le_iff₀ hn₀).mp
    exact hmr.trans (by linarith only [hsmall])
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
  have hl : |((y - m : ℤ) : ℝ)| ≤ 2 * n := by
    push_cast
    calc
      _ ≤ |(y : ℝ)| + |(m : ℝ)| := abs_sub _ _
      _ ≤ _ := by rw [abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]; linarith only [hy, hm₀]
  have hu : |((y + m : ℤ) : ℝ)| ≤ 2 * n := by
    push_cast
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]; linarith
      only [hy, hm₀])
  have hlo := hnmean.2 (y - m) hl
  have hmid := hnmean.2 y (hy.trans (by linarith only [hn₀]))
  have hhi := hnmean.2 (y + m) hu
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

end FPPLattice
