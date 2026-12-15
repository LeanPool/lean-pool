/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Marks.Mass.Exceptional
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Measurable
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Sizes
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Radius
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Tactic.Linarith

/-! Scale and L² estimates used in the response summation. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- A square-integral estimate gives the corresponding L² seminorm bound. -/
theorem mass_eLpNorm_le_of_sq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hi : Integrable (fun ω => f ω ^ 2) P) (h : ∫ ω, f ω ^ 2 ∂P ≤ M ^ 2) :
    eLpNorm f 2 P ≤ ENNReal.ofReal M := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, ← ofReal_norm, Real.norm_eq_abs]
  simp_rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => sq_nonneg (f ω))]
  calc
    _ ≤ ENNReal.ofReal (M ^ 2) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) (by norm_num)
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq hM]

/-- Useful weights have finite L² seminorm. -/
theorem mass_eLpNorm_weight_lt_top (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F) :
    eLpNorm (fun x : ℝ≥0 => (x : ℝ)) 2 F < ⊤ := by
  obtain ⟨b, hb, hpos⟩ := hU.exp_moment
  have hneg : Integrable (fun x : ℝ≥0 => Real.exp (-b * (x : ℝ))) F := by
    refine (integrable_const (1 : ℝ)).mono'
      (measurable_coe_nnreal_real.const_mul (-b)).exp.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le)
      x.coe_nonneg)
  exact ((memLp_two_iff_integrable_sq measurable_coe_nnreal_real.aestronglyMeasurable).2
    (integrable_pow_of_integrable_exp_mul hb.ne' hpos hneg 2)).eLpNorm_lt_top

/-- Uniform upper bounds for the scale and the response displacement, using only the norm. -/
theorem mass_response_scale_upper (μ : PtNorm 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ, 1 ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      scaleR μ ((k : ℝ) ^ 20) t ≤ K * ((k : ℝ) ^ 20) ∧
      scaleR μ ((k : ℝ) ^ 19) t ≤ K * ((k : ℝ) ^ 20) ∧
      (respShift μ k t : ℝ) ≤ K ^ 2 * ((k : ℝ) ^ 20) := by
  obtain ⟨K, hK, hK'⟩ := profileCost_scaleR_one_upper μ
  refine ⟨K, hK, ?_⟩
  intro k hk t ht
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let L := (k : ℝ) ^ 19
  let n := (k : ℝ) ^ 20
  have hLn : L ≤ n := pow_le_pow_right₀ hk' (by norm_num)
  have hL : 1 ≤ L := one_le_pow₀ hk'
  have hn := hL.trans hLn
  have hQ (s : ℝ) (hs : 1 ≤ s) : scaleR μ s t ≤ Real.sqrt s * K := by
    have hh := scaleR_le_sqrt_mul μ zero_lt_one hs t
    rw [div_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hK' t (ht.trans (by norm_num))) (Real.sqrt_nonneg _))
  have hsqrt (s : ℝ) (hs : 1 ≤ s) (hsn : s ≤ n) : scaleR μ s t ≤ K * n :=
    (hQ s hs).trans (by rw [mul_comm K]; exact
      mul_le_mul_of_nonneg_right ((Real.sqrt_le_self_iff.mpr (.inr hs)).trans hsn) hK.le)
  refine ⟨hsqrt n hn le_rfl, hsqrt L hL hLn, (repair_respShift_le μ k t).trans ?_⟩
  exact (repair_scaleW_upper_linear (μ := μ) (t := t) (zero_le_one.trans hL)
    ((FPPLattice.Provider.scaleR_spec μ (zero_lt_one.trans_le hL) t).1.le) (hQ L hL)).trans
    (mul_le_mul_of_nonneg_left hLn (sq_nonneg K))

/-- The layer L² bound is polynomial in the observation scale, even at the initial cut. -/
theorem mass_dStar_polynomial_of_bounds {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {μ : PtNorm 1} {t : ℝ} {L d n : ℕ} (hL : 2 ≤ L) {pr : LayerProblem}
    {y : ℤ} (hy : y ∈ pr.grp .A) (hy0 : pr.price .A y = 0)
    {N C W M : ℝ} (hN : 1 ≤ N) (hC : 0 ≤ C) (hW : 0 ≤ W) (hM : 0 ≤ M)
    (hl : (L : ℝ) ≤ N) (hm : (pr.m : ℝ) ≤ 2 * N)
    (hdual : |dualSlopeCost μ (deriv (slopeCost μ) t)| ≤ C)
    (hs : |pr.q - deriv (slopeCost μ) t| * d ≤ C * N)
    (hwt : eLpNorm (fun x : ℝ≥0 => (x : ℝ)) 2 F ≤ ENNReal.ofReal W)
    (hcut : ∀ᵐ ω ∂P, ∀ j ≤ pr.m, ∀ J, levelMin μ t L pr J ω =
      ⨅ w : ℤ, arrival μ t L pr J ω j w + continuation μ t L pr ω j w)
    (hcont : ∀ᵐ ω ∂P, ∀ j ≤ pr.m, ∀ w, continuation μ t L pr ω j w ≠ ⊥)
    (hfin : ∀ᵐ ω ∂P, ∀ J, ∃ r : ℝ, levelMin μ t L pr J ω = (r : EReal))
    (hlev : ∀ J, eLpNorm (fun ω => (levelMin μ t L pr J ω).toReal) 2 P ≤ ENNReal.ofReal (M * N ^ 2))
    {i : ℕ} (hi : i < pr.m) {b : ℝ} (hb : |b| ≤ N ^ 4) :
    eLpNorm (fun ω => dStar μ t L d n pr ω i b) 2 (sampleLaw F) ≤
      ENNReal.ofReal ((8 * M + 2 + 12 * C + 24 * W) * N ^ 4) := by
  have hn : 0 ≤ N := zero_le_one.trans hN
  let δ := pr.q - deriv (slopeCost μ) t
  let H := dualSlopeCost μ (deriv (slopeCost μ) t)
  refine (mass_dStar_eLpNorm_le hL μ t d n pr i hi hy hy0 hP hcut hcont hfin hlev hb).trans ?_
  have hlen : (L + 2 : ℝ≥0∞) ≤ ENNReal.ofReal (3 * N) := by
    rw [← ENNReal.ofReal_natCast L, ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_add (Nat.cast_nonneg _) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hl, hN])
  have hm' : (2 * pr.m : ℝ≥0∞) ≤ ENNReal.ofReal (4 * N) := by
    rw [← ENNReal.ofReal_natCast pr.m, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by
      norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hm])
  have hH : |H| * L ≤ C * N := mul_le_mul hdual hl (by positivity) hC
  have hδ : N ^ 4 + 2 * |δ| * d ≤ N ^ 4 + 2 * (C * N) := by linarith only [hs]
  calc
    _ ≤ 2 * (4 * ENNReal.ofReal (M * N ^ 2) + ENNReal.ofReal (N ^ 4 + 2 * (C * N)) +
      ENNReal.ofReal (4 * N) * (ENNReal.ofReal (3 * N) * ENNReal.ofReal W +
        ENNReal.ofReal (C * N))) := by gcongr
    _ = ENNReal.ofReal (2 * (4 * (M * N ^ 2) + (N ^ 4 + 2 * (C * N)) +
        4 * N * (3 * N * W + C * N))) := by
      rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_ofNat (n := 4),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hN₂ : N ^ 2 ≤ N ^ 4 := pow_le_pow_right₀ hN (by decide)
      have hN₁ : N ≤ N ^ 4 := le_self_pow₀ hN (by decide)
      nlinarith only [mul_le_mul_of_nonneg_left hN₂ hM, mul_le_mul_of_nonneg_left hN₂ hC,
        mul_le_mul_of_nonneg_left hN₁ hC, mul_le_mul_of_nonneg_left hN₂ hW]

end FPPCurvature
