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
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Curvature.Profile.Double.Greedy
import LeanPool.FPPFluctuations.Curvature.Profile.Double.FlatMean
import LeanPool.FPPFluctuations.Lattice.RegDouble.Adjacent
import LeanPool.FPPFluctuations.Lattice.RegDouble.Chart
import LeanPool.FPPFluctuations.Lattice.RegDouble.Length
import LeanPool.FPPFluctuations.Lattice.RegDouble.Remainder
import LeanPool.FPPFluctuations.Lattice.RegDouble.Trial
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.StripCompare
import LeanPool.FPPFluctuations.Lattice.Symm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adjacent slope derivative increments

Use a negative strip trial at the midpoint and compare it with the mean
positive part. Reflection, subdivision, and compactness give both adjacent
increment bounds (pl:2276–2300). The short-scale argument adapts
Lattice/RegDouble.lean.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem double_short_deriv_increments
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (hC1 : IsC1HolderOnCircle μ (1 / 2))
    {κ k : ℝ} (hκ : 0 < κ)
    (hgap : ∀ t : ℝ, |t| ≤ 2 → |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - κ)
    (hk : 0 < k)
    (hquarter : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, |t| ≤ 2 →
      k * (n : ℝ) ^ (1 / 4 : ℝ) ≤ scaleR μ n t)
    (hneg : ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ n : ℕ, n₀ ≤ n →
      ENNReal.ofReal η ≤ P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
        n * slopeCost μ t - η * scaleR μ n t})
    {A : ℝ} (hA : 0 < A)
    (hflat : ∀ t : ℝ, |t| ≤ 7 / 4 → ∀ n : ℕ, 2 ≤ n →
      0 ≤ ∫ ω, (regFlat μ t (deriv (slopeCost μ) t) 0 n 0 ω).toReal ∂P ∧
      (∫ ω, max 0 (regFlat μ t (deriv (slopeCost μ) t) 0 n 0 ω).toReal ∂P) ≤
        A * scaleR μ n t) :
    ∃ δ C u₀ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 7 / 4 → ∀ u : ℝ, 0 < u → u ≤ u₀ →
        let b := deriv (slopeCost μ)
        b t - b (t - δ * u) ≤ C * (b (t + u) - b t) ∧
        b (t + δ * u) - b t ≤ C * (b t - b (t - u)) := by
  have hW := hU.assumptionW
  have hrefl := timeConstant_refl F P hP μ hμ
  have hd := regDouble_chart_differentiable μ hC1
  have hm := regDouble_deriv_strictMono μ hd hS
  have hcderiv := regDouble_deriv_continuous μ hd hm
  obtain ⟨c, hc, N₁, _, hfree⟩ := hneg
  obtain ⟨D, hD, hstrip⟩ := measure_stripTime_gt_passageTime_add_le_of_isC1HolderOnCircle
    F hW P hP μ hμ hS (by norm_num) (by norm_num) hC1 3 (by norm_num)
  obtain ⟨E, _, hstrip⟩ := hstrip 1
  let L := μ.val (pt2 0 1)
  have hL : 0 ≤ L := apply_nonneg _ _
  obtain ⟨N₃, herr⟩ := regDouble_eventually_trial_errors (B := L / 2) (D := D) (E := E) hc hk
  let N := max N₁ (max 2 N₃)
  have hN₂ : 2 ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hN : 1 ≤ N := (by norm_num : 1 ≤ (2 : ℕ)).trans hN₂
  have hNR : 0 < (N : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN)
  let d := min (1 / 4 : ℝ) (c / 16)
  have hd₀ : 0 < d := lt_min (by norm_num) (by positivity)
  have hd₁ : d ≤ 1 / 4 := min_le_left _ _
  have hdc : d ≤ c / 16 := min_le_right _ _
  let q := min 1 (c * c / (16 * A))
  have hq : 0 < q := lt_min zero_lt_one (by positivity)
  have hq₁ : q ≤ 1 := min_le_left _ _
  obtain ⟨U, hU, hU₄, hsmall⟩ := regDouble_uniform_remainder μ hd hm hcderiv
    (div_pos hd₀ hNR)
  let b := deriv (slopeCost μ)
  have hleft (t : ℝ) (ht : |t| ≤ 7 / 4) (u : ℝ) (hu : 0 < u) (huU : u ≤ U) :
      b t - b (t - (q ^ 2 / 2) * u) ≤ (4 / (q * d)) * (b (t + u) - b t) := by
    obtain ⟨he, hesmall⟩ := hsmall t ht u hu huU
    obtain ⟨n, hnN, hn₀, H, hH, hHsq, hne, hHe⟩ :=
      regDouble_trial_length hd₀ he hu (huU.trans (hU₄.trans (by norm_num))) hN hesmall
    have hn₂ : 2 ≤ n := hN₂.trans hnN
    let t' := t + u / 2
    let z := round ((n : ℝ) * t')
    have ht' : |t'| ≤ 2 := by
      have h := abs_le.mp ht
      exact abs_le.mpr ⟨by dsimp [t']; linarith, by dsimp [t']; linarith [huU.trans hU₄]⟩
    have hround : |(z : ℝ) - n * t'| ≤ 1 / 2 :=
      (abs_sub_comm _ _).trans_le (abs_sub_round _)
    have hcap : |(z : ℝ) - (0 : ℤ)| ≤ 3 * n := by
      have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
      push_cast
      rw [sub_zero]
      have h := abs_sub_le (z : ℝ) (n * t') 0
      rw [sub_zero, sub_zero, abs_mul, abs_of_nonneg hn₀.le] at h
      linarith only [h, hround, mul_le_mul_of_nonneg_left ht' hn₀.le, hnR]
    have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hnN
    have hn₃ : N₃ ≤ n := ((le_max_right 2 N₃).trans (le_max_right N₁ _)).trans hnN
    obtain ⟨hlog, herror⟩ := herr n hn₃
    let R := scaleR μ n t'
    let J := D * Real.log n ^ D
    have hJ : 0 ≤ J := mul_nonneg hD.le
      (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) _)
    have hquarter' := hquarter n (by omega) t' ht'
    have hlog' : J + L / 2 ≤ c / 2 * R :=
      hlog.trans (mul_le_mul_of_nonneg_left hquarter' (half_pos hc).le)
    have hR : H / 2 ≤ R := regDouble_midpoint_test μ hd hm.monotone hu hn₀ hH hHsq
      (hne.trans (by nlinarith only [mul_le_mul_of_nonneg_right hd₁ hH.le, hH]))
    have hrem := mul_le_mul_of_nonneg_left (regDouble_trial_remainder_le μ (t := t) (u := u)) hn₀.le
    have hne' : (n : ℝ) * regTangent μ t (b t) (u / 2) ≤ c / 4 * R := by
      calc
        _ ≤ d * H := by rw [← mul_div_assoc] at hrem; linarith only [hrem, hne]
        _ ≤ (c / 16) * H := mul_le_mul_of_nonneg_right hdc hH.le
        _ ≤ _ := by
          linarith only [mul_le_mul_of_nonneg_left hR hc.le, mul_nonneg hc.le ((half_pos
            hH).le.trans hR)]
    have hb : |b t| ≤ L := by
      rw [← Real.norm_eq_abs]
      apply norm_deriv_le_of_lip' hL
      filter_upwards with s
      simpa only [Real.norm_eq_abs] using abs_slopeCost_sub_le μ s t
    have hroundCost : -(b t * ((z : ℝ) - n * t')) ≤ L / 2 := calc
      _ ≤ |b t * ((z : ℝ) - n * t')| := neg_le_abs _
      _ = |b t| * |(z : ℝ) - n * t'| := abs_mul _ _
      _ ≤ L / 2 := by
        simpa only [← div_eq_mul_inv, one_div, mul_one_div] using
          mul_le_mul hb hround (abs_nonneg _) hL
    have hbudget : (n : ℝ) * slopeCost μ t' - c * R + J -
        regLinear μ t (b t) (vtx 0 0) (vtx n z) ≤ -(c * H / 8) := by
      rw [regLinear_vtx]
      push_cast
      simp only [sub_zero]
      have heq : (n : ℝ) * slopeCost μ t' - c * R + J -
          ((slopeCost μ t - b t * t) * (n : ℝ) + b t * (z : ℝ)) =
        (n : ℝ) * regTangent μ t (b t) (u / 2) - c * R + J - b t * ((z : ℝ) - n * t') := by
        dsimp only [t', regTangent]
        ring
      rw [heq]
      linarith only [hroundCost, hlog', hne', mul_le_mul_of_nonneg_left hR hc.le]
    obtain ⟨hint, _, _, _, hfinite⟩ := double_flat_attained_integrable F hW P hP μ hμ t (b t) κ hκ
      (hgap t (ht.trans (by norm_num))) 0 n 0 (by simpa only [sub_zero, Int.abs_natCast] using
        (show (2 : ℤ) ≤ n by exact_mod_cast hn₂))
    have hint' : Integrable (fun ω => (regFlat μ t (b t) 0 n 0 ω).toReal) P := by
      have h := hint 1
      simp only [pow_one] at h
      exact h.mono ((regFlat_measurable μ t (b t) 0 n 0).ereal_toReal.aestronglyMeasurable)
        (ae_of_all _ fun ω => by simp only [Real.norm_eq_abs, abs_abs, le_rfl])
    have hbad := hstrip n hn₂ 0 0 z hcap
    simp only [zero_add] at hbad
    have htrial := regDouble_trial_measure P μ hc (hfree t' ht' n hn₁)
      (hbad.trans (ENNReal.ofReal_le_ofReal herror)) hJ hbudget
      (hfinite.mono fun _ hw => ⟨hw.1, hw.2.1⟩)
    obtain ⟨hmean, hpos⟩ := hflat t ht n hn₂
    have hpositive := regDouble_positivePart_ge hint' hmean
      (div_pos (mul_pos hc hH) (by norm_num)) htrial
    have hRlo := hpositive.trans hpos
    have hqH : q * H ≤ scaleR μ n t := calc
      _ ≤ (c * c / (16 * A)) * H := mul_le_mul_of_nonneg_right (min_le_right _ _) hH.le
      _ ≤ _ := by
        apply le_of_mul_le_mul_left (?_ : A * _ ≤ A * _) hA
        convert hRlo using 1
        field_simp [hA.ne']
        ring
    exact regDouble_short_of_scale_lower μ hd hm.monotone hq hd₀ hn₀ hu hH hHsq hqH hHe
  have hδ₁ : q ^ 2 / 2 ≤ 1 := by nlinarith only [sq_nonneg q, pow_le_pow_left₀ hq.le hq₁ 2]
  refine ⟨q ^ 2 / 2, 4 / (q * d), U, by positivity, hδ₁, by positivity, hU, ?_⟩
  intro t ht u hu huU
  refine ⟨hleft t ht u hu huU, ?_⟩
  have hbneg (s : ℝ) : b (-s) = -b s := regDouble_deriv_neg μ hd (hrefl 1) s
  have h := hleft (-t) (by rwa [abs_neg]) u hu huU
  rw [show -t - (q ^ 2 / 2) * u = -(t + (q ^ 2 / 2) * u) by ring,
    show -t + u = -(t - u) by ring, hbneg, hbneg, hbneg] at h
  simpa only [neg_sub_neg] using h

/-- d:doubling (pl:2255–2257). -/
theorem slopeCost_deriv_adjacent_doubling_of_useful_of_inputs
    (h_strictConvex_timeConstant_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
          (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
          StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_exists_abs_deriv_slopeCost_le_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
          (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ),
          ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, |t| ≤ T →
            |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - κ)
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights
            P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
          ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
            c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
            scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
            c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_envelopeB_le_mul_scaleR : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hF : UsefulLaw F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
          ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ K → ∀ s : ℝ, 1 ≤ s →
            envelopeB μ (1 / 10) 1 s t ≤ C * scaleR μ s t)
    (h_measure_abs_passageTime_round_sub_gt_le_envelopeB : ∀ (F : Measure ℝ≥0)
          [IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1))
            [IsProbabilityMeasure P]
          (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
          (_hρ' : ρ < 1 / 2) (K : ℝ),
          ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ K → ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 1 ≤ x →
            P {ω | C * x ^ 2 * envelopeB μ ρ 1 n t <
                |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
              ENNReal.ofReal (Real.exp (-x)))
    (h_measure_passageTime_lt_sub_scaleR : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights
            P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
          ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ K → ∀ n : ℕ, n₀ ≤ n →
            ENNReal.ofReal η ≤ P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
              n * slopeCost μ t - η * scaleR μ n t})
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    Differentiable ℝ (slopeCost μ) ∧ Continuous (deriv (slopeCost μ)) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t u : ℝ, 0 < u → -(3 / 2 : ℝ) ≤ t - u → t + u ≤ 3 / 2 →
      0 < deriv (slopeCost μ) t - deriv (slopeCost μ) (t - u) ∧
      0 < deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) t ∧
      deriv (slopeCost μ) t - deriv (slopeCost μ) (t - u) ≤
        C * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) t) ∧
      deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) t ≤
        C * (deriv (slopeCost μ) t - deriv (slopeCost μ) (t - u)) := by
  have hS := h_strictConvex_timeConstant_of_useful F hU P hP μ hμ
  obtain ⟨κ, hκ, hgap⟩ := h_exists_abs_deriv_slopeCost_le_of_useful F hU P hP μ hμ 2
  obtain ⟨k, hk, hscale⟩ := h_scaleR_growth F hU P hP μ hμ 2 (by norm_num)
  have hquarter (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : |t| ≤ 2) :
      k * (n : ℝ) ^ (1 / 4 : ℝ) ≤ scaleR μ n t :=
    (hscale t ht 1 n le_rfl (by exact_mod_cast hn)).2.2
  have hC1 := regDouble_circle_of_quarter_power μ (timeConstant_swap F P hP μ hμ)
    (timeConstant_refl F P hP μ hμ) hk hquarter
  have hd := regDouble_chart_differentiable μ hC1
  have hm := regDouble_deriv_strictMono μ hd hS
  have hc := regDouble_deriv_continuous μ hd hm
  obtain ⟨A, hA, hflat⟩ := flat_mean_nonneg_posPart_le_of_useful_of_inputs
    h_strictConvex_timeConstant_of_useful h_exists_abs_deriv_slopeCost_le_of_useful
    h_scaleR_growth h_envelopeB_le_mul_scaleR h_measure_abs_passageTime_round_sub_gt_le_envelopeB
    F hU P hP μ hμ
  obtain ⟨δ, C, U, hδ, _, hC, hU₀, hshort⟩ :=
    double_short_deriv_increments F hU P hP μ hμ hS hC1 hκ hgap hk hquarter
      (h_measure_passageTime_lt_sub_scaleR F hU P hP μ hμ 2 (by norm_num)) hA
      (fun t ht n hn => (hflat t ht n hn 0 n 0 (by simp)).2)
  exact ⟨hd, hc, regDouble_adjacent_of_short _ hc hm hδ hC hU₀ hshort⟩

end FPPCurvature
