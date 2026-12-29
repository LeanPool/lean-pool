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
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Lattice.Defs
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.Curv
import LeanPool.FPPFluctuations.Lattice.Tails.BlockFin
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationScale
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationTails
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Optimization of the aperture block tail

The real block scale gives the moderate-deviation estimate. Classical concentration
and the prescribed-path tail give the linear regime in `aperture.tex:693–694`.
-/

public section

namespace FPPLattice.Provider

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

private theorem tails_norm_point_vtx_le (n : ℕ) (y : ℤ)
    (hy : |(y : ℝ)| ≤ 2 * n) : ‖point (vtx n y)‖ ≤ 3 * n := by
  have hsq : ‖point (vtx n y)‖ ^ 2 = (n : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
    rw [norm_point_sq, PiLp.norm_sq_eq_of_L2]
    simp [vtx, transversePoint, Real.norm_eq_abs, sq_abs]
  have hysq : (y : ℝ) ^ 2 ≤ (2 * n) ^ 2 := by
    rw [← sq_abs (y : ℝ)]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  nlinarith only [hsq, hysq, Nat.cast_nonneg (α := ℝ) n, norm_nonneg (point (vtx n y))]

private theorem tails_mean_error_le {n R : ℝ} (hn : 1 ≤ n) (hR : 0 ≤ R) (hRn : R ≤ 3 * n) :
    Real.sqrt R * Real.log (2 + R) ≤ 40 * n ^ ((3 : ℝ) / 4) := by
  have hn₀ : 0 ≤ n := zero_le_one.trans hn
  have hroot : Real.sqrt R ≤ 2 * n ^ ((1 : ℝ) / 2) := by
    calc
      _ ≤ Real.sqrt (4 * n) := Real.sqrt_le_sqrt (by linarith only [hRn, hn₀])
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_eq_rpow n,
          show Real.sqrt 4 = 2 from
            (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)]
  have hlog : Real.log (2 + R) ≤ 20 * n ^ ((1 : ℝ) / 4) := by
    have hpow : (5 : ℝ) ^ ((1 : ℝ) / 4) ≤ 5 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5)
          (by norm_num : (1 : ℝ) / 4 ≤ 1)
    calc
      _ ≤ (2 + R) ^ ((1 : ℝ) / 4) / (1 / 4) :=
        Real.log_le_rpow_div (by positivity) (by norm_num)
      _ ≤ (5 * n) ^ ((1 : ℝ) / 4) / (1 / 4) :=
        div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) (by linarith only [hRn, hn]) (by norm_num))
          (by norm_num)
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) hn₀]
        have h := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hn₀ ((1 : ℝ) / 4))
        linarith only [h]
  calc
    _ ≤ (2 * n ^ ((1 : ℝ) / 2)) * (20 * n ^ ((1 : ℝ) / 4)) :=
      mul_le_mul hroot hlog (Real.log_nonneg (by linarith only [hR])) (by positivity)
    _ = _ := by
      rw [show (3 : ℝ) / 4 = 1 / 2 + 1 / 4 by norm_num, Real.rpow_add (zero_lt_one.trans_le hn)]
      ring

private theorem tails_concentration_threshold {H L A a R : ℝ}
    (hH : 0 ≤ H) (hL : 0 < L) (hA : 0 < A) (ha : 0 < a)
    (hRH : R ≤ 3 / L * H) (hquad : a ≤ L / (48 * A ^ 2)) (hlin : a ≤ 1 / (4 * A)) :
    A * (Real.sqrt (R * (a * H)) + a * H) ≤ H / 2 := by
  have hlin' := (le_div_iff₀ (show 0 < 4 * A by positivity)).mp hlin
  have hquad' : 3 / L * a ≤ (1 / (4 * A)) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hquad (show 0 ≤ 3 / L by positivity)
    refine h.trans_eq ?_
    field_simp
    ring
  have hroot : Real.sqrt (R * (a * H)) ≤ (1 / (4 * A)) * H := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ (3 / L * H) * (a * H) := mul_le_mul_of_nonneg_right hRH (by positivity)
      _ = (3 / L * a) * H ^ 2 := by ring
      _ ≤ (1 / (4 * A)) ^ 2 * H ^ 2 := mul_le_mul_of_nonneg_right hquad' (sq_nonneg _)
      _ = _ := (mul_pow _ _ _).symm
  have hroot' := mul_le_mul_of_nonneg_left hroot hA.le
  have hlin'' := mul_le_mul_of_nonneg_right hlin' hH
  have he : A * ((1 / (4 * A)) * H) = H / 4 := by field_simp
  rw [he] at hroot'
  linarith only [hroot', hlin'']

private theorem tails_large_threshold (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (L : ℝ) (hL : 0 < L) :
    ∃ a K H₀ : ℝ, 0 < a ∧ 1 ≤ K ∧ 0 < H₀ ∧
      ∀ (n : ℕ) (y : ℤ), 1 ≤ n → |(y : ℝ)| ≤ 2 * n → ∀ H : ℝ, L * n ≤ H → H₀ ≤ H →
        P {ω | H < |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
          ENNReal.ofReal (K * Real.exp (-(a * H))) := by
  obtain ⟨A, hA, hconc⟩ := measure_abs_passageTime_sub_integral_gt_le F hW
  obtain ⟨M, hM, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  obtain ⟨B, b, hB, hb, hwalk⟩ := measure_walkCost_gt_le F hW.1
  obtain ⟨N₀, hN₀⟩ := (tendsto_atTop_atTop.mp
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4))) (80 * M / L)
  let N := max 1 N₀
  -- The three bounds on the rate account for the walk, square-root, and linear terms.
  let a := min (b / 2) (min (L / (48 * A ^ 2)) (1 / (4 * A)))
  let K := max 1 B
  let H₀ := max (1 / a) (12 * N * (B + weightMean F))
  have ha : 0 < a := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hK : 1 ≤ K := le_max_left _ _
  have hN : 1 ≤ N := le_max_left _ _
  have hH₀ : 0 < H₀ := (by positivity : 0 < 1 / a).trans_le (le_max_left _ _)
  have hw : 0 ≤ weightMean F := weightMean_nonneg F
  refine ⟨a, K, H₀, ha, hK, hH₀, fun n y hn hy H hLH hHH => ?_⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hH := hH₀.trans_le hHH
  have hv : (0 : Vertex 1) ≠ vtx n y := by
    intro he
    have hz : (0 : ℤ) = n := congrArg Prod.fst he
    have hz' : n = 0 := by exact_mod_cast hz.symm
    omega
  let R := ‖point (vtx n y) - point (0 : Vertex 1)‖
  let m := ∫ ω, (passageTime ω 0 (vtx n y) : ℝ) ∂P
  let g := (n : ℝ) * slopeCost μ ((y : ℝ) / n)
  have hR : 0 ≤ R := norm_nonneg _
  have hRn : R ≤ 3 * n := by
    simpa only [R, point_zero, sub_zero] using tails_norm_point_vtx_le n y hy
  have hcenter : μ.val (point (vtx n y) - point 0) = g := by
    rw [point_zero, sub_zero, norm_point_vtx_eq_mul_slopeCost μ n hn y]
  obtain ⟨hlo, hhi⟩ := hmean P hP μ hμ 0 (vtx n y) hv
  change μ.val (point (vtx n y) - point 0) ≤ m at hlo
  change m ≤ μ.val (point (vtx n y) - point 0) + M * Real.sqrt R * Real.log (2 + R) at hhi
  rw [hcenter] at hlo hhi
  -- Above N the nonrandom error uses at most half the threshold.
  by_cases hnN : N ≤ (n : ℝ)
  · have hbias₀ : M * Real.sqrt R * Real.log (2 + R) ≤ H / 2 := by
      have hquarter : 80 * M / L ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
        hN₀ n ((le_max_right 1 N₀).trans hnN)
      have hcoeff : 40 * M ≤ (L / 2) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
        have h := (div_le_iff₀ hL).mp hquarter
        linarith only [h]
      have hsum : (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) = n := by
        rw [← Real.rpow_add (zero_lt_one.trans_le hn'), show (1 : ℝ) / 4 + 3 / 4 = 1 by norm_num,
          Real.rpow_one]
      calc
        _ ≤ (40 * M) * (n : ℝ) ^ ((3 : ℝ) / 4) := by
          have h := mul_le_mul_of_nonneg_left (tails_mean_error_le hn' hR hRn) hM.le
          linarith only [h]
        _ ≤ ((L / 2) * (n : ℝ) ^ ((1 : ℝ) / 4)) * (n : ℝ) ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hn₀ _)
        _ = L * n / 2 := by rw [mul_assoc, hsum]; ring
        _ ≤ _ := by linarith only [hLH]
    have hbias : |m - g| ≤ H / 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
      linarith only [hhi, hbias₀]
    have hv₁ : 1 ≤ a * H := by
      have h := (div_le_iff₀ ha).mp ((le_max_left (1 / a) _).trans hHH)
      simpa only [mul_comm H a] using h
    have hRH : R ≤ 3 / L * H := by
      have h : (n : ℝ) ≤ H / L := (le_div_iff₀ hL).2 (by rwa [mul_comm])
      calc
        _ ≤ 3 * (n : ℝ) := hRn
        _ ≤ 3 * (H / L) := mul_le_mul_of_nonneg_left h (by norm_num)
        _ = _ := by ring
    have hth := tails_concentration_threshold hH.le hL hA ha hRH
      ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _))
    refine (measure_mono ?_).trans ((hconc P hP 0 (vtx n y) hv (a * H) hv₁).trans ?_)
    · intro ω hω
      change H < |(passageTime ω 0 (vtx n y) : ℝ) - g| at hω
      change A * (Real.sqrt (R * (a * H)) + a * H) < |(passageTime ω 0 (vtx n y) : ℝ) - m|
      have htri := abs_sub_le (passageTime ω 0 (vtx n y) : ℝ) m g
      linarith only [hω, htri, hbias, hth]
    · apply ENNReal.ofReal_le_ofReal
      exact le_mul_of_one_le_left (Real.exp_pos _).le hK
  · -- For bounded n the lower deviation is impossible and a shortest walk controls the upper tail.
    obtain ⟨γ, hγ, hlen⟩ := exists_isPath_length_eq_l1Dist 0 (vtx n y)
    have hlen' : (γ.length : ℝ) ≤ 6 * N := by
      have hd := l1Dist_zero_le_norm_point (vtx n y)
      have hd' : (γ.length : ℝ) ≤ 2 * R := by
        norm_num at hd
        simpa only [hlen, R, point_zero, sub_zero] using hd
      linarith only [hd', hRn, le_of_not_ge hnN]
    have hbudget : 6 * N * (B + weightMean F) ≤ H / 2 := by
      have h := (le_max_right (1 / a) (12 * N * (B + weightMean F))).trans hHH
      linarith only [h]
    have hcost : B * γ.length ≤ H / 2 := calc
      _ ≤ B * (6 * N) := mul_le_mul_of_nonneg_left hlen' hB.le
      _ ≤ _ := by nlinarith only [hbudget, mul_nonneg (show 0 ≤ 6 * N by positivity) hw]
    have hg₀ : 0 ≤ g := by rw [← hcenter]; exact apply_nonneg _ _
    have hg : g ≤ H := by
      obtain ⟨p, hp, hmoment⟩ := hW.1
      have hm := IsIIDWeights.integral_passageTime_le hP (integrable_coe_of_exp hp hmoment) 0 (vtx
        n y)
      change m ≤ (l1Dist 0 (vtx n y) : ℝ) * weightMean F at hm
      rw [← hlen] at hm
      have h := mul_le_mul_of_nonneg_right hlen' hw
      nlinarith only [hlo, hm, h, hbudget, mul_nonneg (show 0 ≤ 6 * N by positivity) hB.le, hH.le]
    refine (measure_mono ?_).trans ((hwalk P hP γ hγ.isTrail (H / 2) (by positivity)).trans ?_)
    · intro ω hω
      change H < |(passageTime ω 0 (vtx n y) : ℝ) - g| at hω
      change B * γ.length + H / 2 < (walkCost ω γ : ℝ)
      have hT : 0 ≤ (passageTime ω 0 (vtx n y) : ℝ) := NNReal.coe_nonneg _
      have hside := (lt_abs.mp hω).resolve_right (by linarith only [hT, hg])
      have hwalk' : (passageTime ω 0 (vtx n y) : ℝ) ≤ (walkCost ω γ : ℝ) := by
        exact_mod_cast passageTime_le_walkCost ω γ
      linarith only [hside, hcost, hg₀, hwalk']
    · apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul (le_max_right _ _) _ (Real.exp_pos _).le (zero_le_one.trans hK)
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      calc
        a * H ≤ (b / 2) * H := mul_le_mul_of_nonneg_right (min_le_left _ _) hH.le
        _ ≤ b * (γ.length + H / 2) := by
          nlinarith only [mul_nonneg hb.le (Nat.cast_nonneg (α := ℝ) γ.length)]

private theorem tails_block_scale {B n u H D s₀ : ℝ}
    (hB : 0 < B) (hn : 0 < n) (hu : 0 < u) (hD : 0 ≤ D) (hs₀ : 0 < s₀)
    (hsmall : B * n ^ ((1 : ℝ) / 3) ≤ H)
    (hlarge : H ≤ (B * s₀ ^ (-(2 : ℝ) / 3)) * n)
    (hcurv : B * n * D ^ 2 ≤ H) (hdev : u * n ^ ((1 : ℝ) / 3) ≤ H) :
    ∃ s : ℝ, s₀ ≤ s ∧ s ≤ n ∧ D ≤ s ^ (-(1 : ℝ) / 3) ∧
      B * (n / s) * s ^ ((1 : ℝ) / 3) = H ∧
      u ^ ((3 : ℝ) / 2) ≤ B ^ ((3 : ℝ) / 2) * (n / s) := by
  have hH : 0 < H := (mul_pos hB (Real.rpow_pos_of_pos hn _)).trans_le hsmall
  -- Invert the decreasing threshold B n s^(-2/3).
  let z := B * n / H
  let s := z ^ ((3 : ℝ) / 2)
  have hz : 0 < z := div_pos (mul_pos hB hn) hH
  have hs : 0 < s := Real.rpow_pos_of_pos hz _
  have hscale {x : ℝ} (hx : 0 < x) :
      B * n * x ^ (-(2 : ℝ) / 3) = B * n / x ^ ((2 : ℝ) / 3) := by
    rw [show -(2 : ℝ) / 3 = -(2 / 3) by ring, Real.rpow_neg hx.le, div_eq_mul_inv (B * n)]
  have hsmall' : B * n / n ^ ((2 : ℝ) / 3) ≤ H := by
    have he : n / n ^ ((2 : ℝ) / 3) = n ^ ((1 : ℝ) / 3) := by
      conv_lhs => arg 1; rw [← Real.rpow_one n]
      rw [← Real.rpow_sub hn]
      norm_num
    rwa [mul_div_assoc, he]
  have hzle : z ≤ n ^ ((2 : ℝ) / 3) := by
    apply (div_le_iff₀ hH).2
    have h := (div_le_iff₀ (Real.rpow_pos_of_pos hn ((2 : ℝ) / 3))).1 hsmall'
    simpa only [mul_comm H] using h
  have hle_z : s₀ ^ ((2 : ℝ) / 3) ≤ z := by
    rw [mul_right_comm B, hscale hs₀] at hlarge
    apply (le_div_iff₀ hH).2
    have h := (le_div_iff₀ (Real.rpow_pos_of_pos hs₀ ((2 : ℝ) / 3))).1 hlarge
    simpa only [mul_comm H] using h
  have hpow {x : ℝ} (hx : 0 ≤ x) : (x ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) = x := by
    rw [← Real.rpow_mul hx, show (2 : ℝ) / 3 * (3 / 2) = 1 by norm_num, Real.rpow_one]
  have hs₀le : s₀ ≤ s := by
    rw [← hpow hs₀.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hs₀.le _) hle_z (by norm_num)
  have hsn : s ≤ n := by
    rw [← hpow hn.le]
    exact Real.rpow_le_rpow hz.le hzle (by norm_num)
  have hs23 : s ^ ((2 : ℝ) / 3) = z := by
    dsimp only [s]
    rw [← Real.rpow_mul hz.le, show (3 : ℝ) / 2 * (2 / 3) = 1 by norm_num, Real.rpow_one]
  have heq : B * n * s ^ (-(2 : ℝ) / 3) = H := by
    rw [hscale hs, hs23]
    dsimp only [z]
    field_simp
  have hsl : (s ^ (-(1 : ℝ) / 3)) ^ (2 : ℕ) = s ^ (-(2 : ℝ) / 3) := by
    rw [← Real.rpow_two (s ^ (-(1 : ℝ) / 3)), ← Real.rpow_mul hs.le]
    congr 1
    ring
  refine ⟨s, hs₀le, hsn, ?_, ?_, ?_⟩
  · have h := (mul_le_mul_iff_right₀ (mul_pos hB hn)).1 (hcurv.trans_eq heq.symm)
    rw [← hsl] at h
    exact (pow_le_pow_iff_left₀ hD (Real.rpow_nonneg hs.le _) (n := 2) two_ne_zero).1 h
  · have hquot : s ^ ((1 : ℝ) / 3) / s = s ^ (-(2 : ℝ) / 3) := by
      conv_lhs => arg 2; rw [← Real.rpow_one s]
      rw [← Real.rpow_sub hs]
      congr 1
      ring
    calc
      _ = B * n * (s ^ ((1 : ℝ) / 3) / s) := by ring
      _ = H := by rw [hquot, heq]
  · have huz : z ≤ (B / u) * n ^ ((2 : ℝ) / 3) := by
      have h := div_le_div_of_nonneg_left (mul_nonneg hB.le hn.le)
        (mul_pos hu (Real.rpow_pos_of_pos hn _)) hdev
      refine h.trans_eq ?_
      have he : n ^ ((1 : ℝ) / 3) * n ^ ((2 : ℝ) / 3) = n := by
        rw [← Real.rpow_add hn, show (1 : ℝ) / 3 + 2 / 3 = 1 by norm_num, Real.rpow_one]
      have hden : 0 < n ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn _
      field_simp [hu.ne', hden.ne']
      exact he.symm
    have hsle : s ≤ (B ^ ((3 : ℝ) / 2) / u ^ ((3 : ℝ) / 2)) * n := by
      have h := Real.rpow_le_rpow hz.le huz (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rwa [Real.mul_rpow (by positivity : 0 ≤ B / u) (Real.rpow_nonneg hn.le _),
        hpow hn.le, Real.div_rpow hB.le hu.le] at h
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hs).2
    rw [div_mul_eq_mul_div] at hsle
    rw [mul_comm]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hu ((3 : ℝ) / 2))).1 hsle

/-- The optimized aperture tail, conditional on the real-scale block estimate. -/
theorem measure_abs_passageTime_sub_gt_le_of_bounds_of_atom_lt_half_of_inputs
    (h_exists_measure_abs_passageTime_sub_gt_le_block : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (t₀ : ℝ) (_ht₀ : |t₀| ≤ 1)
      (d₀ D₀ b₀ δ r : ℝ) (_hd₀ : 0 < d₀) (_hD₀ : 0 < D₀) (_hδ : 1 / 2 < δ) (_hδ₁ : δ ≤
        1) (_hr : 0 < r)
      (_hG : ∀ v : ℝ, |v| ≤ r →
        d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
          slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ)),
      ∃ c C s₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ s₀ ∧ ∀ (n : ℕ) (y : ℤ),
        1 ≤ n → |(y : ℝ)| ≤ 2 * n →
        ∀ s : ℝ, s₀ ≤ s → s ≤ n → |(y : ℝ) / n - t₀| ≤ s ^ (-(1 : ℝ) / 3) →
          P {ω | C * ((n : ℝ) / s) * s ^ ((1 : ℝ) / 3) <
              |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
            ENNReal.ofReal (C * Real.exp (-(c * ((n : ℝ) / s)))))
    (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ u : ℝ, 1 ≤ u →
      P {ω | C * n * ((y : ℝ) / n - t₀) ^ 2 + u * (n : ℝ) ^ ((1 : ℝ) / 3) <
          |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
        ENNReal.ofReal
          (C * Real.exp (-(c * min (u ^ ((3 : ℝ) / 2)) (u * (n : ℝ) ^ ((1 : ℝ) / 3))))) := by
  obtain ⟨β, B, s₀, hβ, hB, hs₀, hblock⟩ := h_exists_measure_abs_passageTime_sub_gt_le_block
    F hexp hatom P hP μ hμ t₀ ht₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  let L := B * s₀ ^ (-(2 : ℝ) / 3)
  have hL : 0 < L := mul_pos hB (Real.rpow_pos_of_pos (zero_lt_one.trans_le hs₀) _)
  obtain ⟨a, K, H₀, ha, hK, hH₀, hlarge⟩ :=
    tails_large_threshold F (assumptionW_of_atom_lt_half F hexp hatom) P hP μ hμ L hL
  let c := min a (β / B ^ ((3 : ℝ) / 2))
  -- The exponential term in C allows the probability-one bounds at bounded exponents.
  let C := B + K + Real.exp (c * (B ^ ((3 : ℝ) / 2) + H₀))
  have hc : 0 < c := lt_min ha (by positivity)
  have hBK : B ≤ C := by dsimp only [C]; linarith only [hK, Real.exp_pos (c * (B ^ ((3 : ℝ) / 2) +
    H₀))]
  have hKC : K ≤ C := by dsimp only [C]; linarith only [hB, Real.exp_pos (c * (B ^ ((3 : ℝ) / 2) +
    H₀))]
  have hEC : Real.exp (c * (B ^ ((3 : ℝ) / 2) + H₀)) ≤ C := by
    dsimp only [C]
    linarith only [hB, hK]
  refine ⟨c, C, hc, hB.trans_le hBK, fun n hn y hy u hu => ?_⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  have hu₀ := zero_lt_one.trans_le hu
  let D := |(y : ℝ) / n - t₀|
  let Q := (n : ℝ) ^ ((1 : ℝ) / 3)
  let H := C * n * D ^ 2 + u * Q
  let E := min (u ^ ((3 : ℝ) / 2)) (u * Q)
  have hQ : 0 < Q := Real.rpow_pos_of_pos hn₀ _
  have hDH : B * n * D ^ 2 ≤ H := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBK hn₀.le) (sq_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg hu₀.le hQ.le))
  have huH : u * Q ≤ H := le_add_of_nonneg_left (by positivity)
  have hE : 0 ≤ E := le_min (Real.rpow_nonneg hu₀.le _) (by positivity)
  rw [← sq_abs ((y : ℝ) / n - t₀)]
  change P {ω | H < |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
    ENNReal.ofReal (C * Real.exp (-(c * E)))
  have htrivial (hE' : E ≤ B ^ ((3 : ℝ) / 2) + H₀) :
      1 ≤ ENNReal.ofReal (C * Real.exp (-(c * E))) := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    calc
      1 = Real.exp (c * E) * Real.exp (-(c * E)) := by rw [← Real.exp_add, add_neg_cancel,
        Real.exp_zero]
      _ ≤ C * Real.exp (-(c * E)) :=
        mul_le_mul_of_nonneg_right
          ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hE' hc.le)).trans hEC) (Real.exp_pos
            _).le
  by_cases hsmall : H < B * Q
  · refine (prob_le_one (μ := P)).trans (htrivial ?_)
    have huB : u ≤ B := le_of_lt (lt_of_mul_lt_mul_right (huH.trans_lt hsmall) hQ.le)
    exact (min_le_left _ _).trans
      ((Real.rpow_le_rpow hu₀.le huB (by norm_num)).trans (le_add_of_nonneg_right hH₀.le))
  by_cases hmiddle : H ≤ L * n
  · obtain ⟨s, hss₀, hsn, hclose, heq, hratio⟩ :=
      tails_block_scale hB hn₀ hu₀ (abs_nonneg _) (zero_lt_one.trans_le hs₀)
        (le_of_not_gt hsmall) hmiddle hDH huH
    rw [← heq]
    refine (hblock n y hn hy s hss₀ hsn hclose).trans (ENNReal.ofReal_le_ofReal ?_)
    have hrate : c * E ≤ β * ((n : ℝ) / s) := calc
      _ ≤ (β / B ^ ((3 : ℝ) / 2)) * E :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hE
      _ ≤ (β / B ^ ((3 : ℝ) / 2)) * (B ^ ((3 : ℝ) / 2) * ((n : ℝ) / s)) :=
        mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hratio) (by positivity)
      _ = _ := by field_simp
    exact mul_le_mul hBK (Real.exp_le_exp.mpr (neg_le_neg hrate)) (Real.exp_pos _).le
      (hB.trans_le hBK).le
  by_cases hhigh : H₀ ≤ H
  · refine (hlarge n y hn hy H (le_of_not_ge hmiddle) hhigh).trans (ENNReal.ofReal_le_ofReal ?_)
    have hrate : c * E ≤ a * H :=
      mul_le_mul (min_le_left _ _) ((min_le_right _ _).trans huH) hE ha.le
    exact mul_le_mul hKC (Real.exp_le_exp.mpr (neg_le_neg hrate)) (Real.exp_pos _).le
      (zero_le_one.trans (hK.trans hKC))
  · exact (prob_le_one (μ := P)).trans (htrivial
      ((min_le_right _ _).trans (huH.trans ((le_of_not_ge hhigh).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg hB.le _))))))

/-- The optimized two-sided aperture tail (aperture.tex, Theorem tails). -/
theorem measure_abs_passageTime_sub_gt_le_of_bounds_of_atom_lt_half (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ u : ℝ, 1 ≤ u →
      P {ω | C * n * ((y : ℝ) / n - t₀) ^ 2 + u * (n : ℝ) ^ ((1 : ℝ) / 3) <
          |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
        ENNReal.ofReal
          (C * Real.exp (-(c * min (u ^ ((3 : ℝ) / 2)) (u * (n : ℝ) ^ ((1 : ℝ) / 3))))) :=
  measure_abs_passageTime_sub_gt_le_of_bounds_of_atom_lt_half_of_inputs
    exists_measure_abs_passageTime_sub_gt_le_block F hexp hatom P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG

end FPPLattice.Provider
