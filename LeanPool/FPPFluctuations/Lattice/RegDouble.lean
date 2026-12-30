/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegDouble.Measure
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Lattice.RegDouble.Adjacent
import LeanPool.FPPFluctuations.Lattice.RegDouble.Chart
import LeanPool.FPPFluctuations.Lattice.RegDouble.Length
import LeanPool.FPPFluctuations.Lattice.RegDouble.Remainder
import LeanPool.FPPFluctuations.Lattice.RegDouble.Trial
import LeanPool.FPPFluctuations.Lattice.RegFlat
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.StripCompare
import LeanPool.FPPFluctuations.Lattice.Symm
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adjacent increments of the regularity measure

The short comparison uses a strip trial at the midpoint of the right-hand
interval. Reflection supplies the other short inequality, and subdivision
and compactness extend the estimates to the chart of the main theorem.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

/-- Short adjacent comparison with the four exact pending REG inputs. -/
theorem reg_deriv_short_mass_of_atom_lt_half_of_inputs
    (h_reg_scaleR_bounds_wide_chart : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c C ξ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
          ∀ t : ℝ, |t| ≤ 2 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
            c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
            scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
            c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t ∧
            scaleR μ s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ))
    (h_reg_passageTime_scaleR_bounds_wide_chart : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ t : ℝ, |t| ≤ 2 → ∀ n : ℕ, n₀ ≤ n →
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
    (h_reg_integral_flat_nonneg_of_atom_lt_half : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (t : ℝ) (_ht : |t| ≤ 7 / 4) (a a' x : ℤ) (_ha : 2
          ≤ |a' - a|),
        0 ≤ ∫ ω, (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal ∂P)
    (h_reg_integral_flat_posPart_le_of_atom_lt_half : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
          ∀ t : ℝ, |t| ≤ 7 / 4 → ∀ n : ℕ, N ≤ n → ∀ a a' x : ℤ, |a' - a| = n →
            (∫ ω, max 0 (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal ∂P) ≤
              C * scaleR μ n t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ δ C u₀ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 7 / 4 → ∀ u : ℝ, 0 < u → u ≤ u₀ →
        let b := deriv (slopeCost μ)
        b t - b (t - δ * u) ≤ C * (b (t + u) - b t) ∧
        b (t + δ * u) - b t ≤ C * (b t - b (t - u)) := by
  obtain ⟨k, _, _, hk, _, _, _, hscale⟩ :=
    h_reg_scaleR_bounds_wide_chart F hexp hatom P hP μ hμ
  have hquarter (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : |t| ≤ 2) :
      k * (n : ℝ) ^ (1 / 4 : ℝ) ≤ scaleR μ n t :=
    (hscale t ht 1 n le_rfl (by exact_mod_cast hn)).2.2.1
  have hW := assumptionW_of_atom_lt_half F hexp hatom
  have hS := strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ
  have hrefl := timeConstant_refl F P hP μ hμ
  have hC1 := regDouble_circle_of_quarter_power μ (timeConstant_swap F P hP μ hμ) hrefl hk hquarter
  have hd := regDouble_chart_differentiable μ hC1
  have hm := regDouble_deriv_strictMono μ hd hS
  have hcderiv := regDouble_deriv_continuous μ hd hm
  obtain ⟨c, _, hc, _, N₁, hfree⟩ :=
    h_reg_passageTime_scaleR_bounds_wide_chart F hexp hatom P hP μ hμ
  obtain ⟨A, hA, N₂, hN₂, hpos⟩ :=
    h_reg_integral_flat_posPart_le_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨D, hD, hstrip⟩ := measure_stripTime_gt_passageTime_add_le_of_isC1HolderOnCircle
    F hW P hP μ hμ hS (by norm_num) (by norm_num) hC1 3 (by norm_num)
  obtain ⟨E, _, hstrip⟩ := hstrip 1
  let L := μ.val (pt2 0 1)
  have hL : 0 ≤ L := apply_nonneg _ _
  obtain ⟨N₃, herr⟩ := regDouble_eventually_trial_errors (B := L / 2) (D := D) (E := E) hc hk
  let N := max N₁ (max N₂ N₃)
  have hN₂' : N₂ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hN : 1 ≤ N := (by omega : 1 ≤ N₂).trans hN₂'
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
    have hn₂ : 2 ≤ n := hN₂.trans (hN₂'.trans hnN)
    have hwidth : |(n : ℤ) - 0| = (n : ℤ) := by simp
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
    have hn₃ : N₃ ≤ n := ((le_max_right N₂ N₃).trans (le_max_right N₁ _)).trans hnN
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
    obtain ⟨hint, _, _, _, hfinite⟩ := regFlat_attained_integrable_of_atom_lt_half F hexp
      hatom P hP μ hμ t (b t) (ht.trans (by norm_num)) (regDouble_support μ hd hm.monotone t)
      0 n 0 (by rw [hwidth]; exact_mod_cast hn₂)
    have hint' : Integrable (fun ω => (regFlat μ t (b t) 0 n 0 ω).toReal) P := by
      have h := hint 1
      simp only [pow_one] at h
      exact h.mono ((regFlat_measurable μ t (b t) 0 n 0).ereal_toReal.aestronglyMeasurable)
        (ae_of_all _ fun ω => by simp only [Real.norm_eq_abs, abs_abs, le_rfl])
    have hbad := hstrip n hn₂ 0 0 z hcap
    simp only [zero_add] at hbad
    have htrial := regDouble_trial_measure P μ hc (hfree t' ht' n hn₁).2.2.2.2
      (hbad.trans (ENNReal.ofReal_le_ofReal herror)) hJ hbudget
      (hfinite.mono fun _ hw => ⟨hw.1, hw.2.1⟩)
    have hmean := h_reg_integral_flat_nonneg_of_atom_lt_half F hexp hatom P hP μ hμ
      t ht 0 n 0 (by rw [hwidth]; exact_mod_cast hn₂)
    have hpositive := regDouble_positivePart_ge hint' hmean
      (div_pos (mul_pos hc hH) (by norm_num)) htrial
    have hRlo := hpositive.trans (hpos t ht n (hN₂'.trans hnN) 0 n 0 hwidth)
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

/-- REG-3, adjacent masses of the non-atomic derivative measure of the slope cost. -/
theorem exists_reg_adjacent_deriv_increments_of_atom_lt_half_of_inputs
    (h_reg_scaleR_bounds_wide_chart : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c C ξ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
          ∀ t : ℝ, |t| ≤ 2 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
            c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
            scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
            c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t ∧
            scaleR μ s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ))
    (h_reg_passageTime_scaleR_bounds_wide_chart : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ t : ℝ, |t| ≤ 2 → ∀ n : ℕ, n₀ ≤ n →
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
    (h_reg_integral_flat_nonneg_of_atom_lt_half : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (t : ℝ) (_ht : |t| ≤ 7 / 4) (a a' x : ℤ) (_ha : 2
          ≤ |a' - a|),
        0 ≤ ∫ ω, (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal ∂P)
    (h_reg_integral_flat_posPart_le_of_atom_lt_half : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
          ∀ t : ℝ, |t| ≤ 7 / 4 → ∀ n : ℕ, N ≤ n → ∀ a a' x : ℤ, |a' - a| = n →
            (∫ ω, max 0 (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal ∂P) ≤
              C * scaleR μ n t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    Differentiable ℝ (slopeCost μ) ∧ Continuous (deriv (slopeCost μ)) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t u : ℝ, 0 < u → -(3 / 2 : ℝ) ≤ t - u → t + u ≤ 3 / 2 →
      let b := deriv (slopeCost μ)
      0 < b t - b (t - u) ∧ 0 < b (t + u) - b t ∧
      b t - b (t - u) ≤ C * (b (t + u) - b t) ∧
      b (t + u) - b t ≤ C * (b t - b (t - u)) := by
  obtain ⟨k, _, _, hk, _, _, _, hscale⟩ :=
    h_reg_scaleR_bounds_wide_chart F hexp hatom P hP μ hμ
  have hquarter (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : |t| ≤ 2) :
      k * (n : ℝ) ^ (1 / 4 : ℝ) ≤ scaleR μ n t :=
    (hscale t ht 1 n le_rfl (by exact_mod_cast hn)).2.2.1
  have hd := regDouble_chart_differentiable μ
    (regDouble_circle_of_quarter_power μ (timeConstant_swap F P hP μ hμ)
      (timeConstant_refl F P hP μ hμ) hk hquarter)
  have hm := regDouble_deriv_strictMono μ hd
    (strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ)
  have hc := regDouble_deriv_continuous μ hd hm
  obtain ⟨δ, C, U, hδ, _, hC, hU, hshort⟩ := reg_deriv_short_mass_of_atom_lt_half_of_inputs
    h_reg_scaleR_bounds_wide_chart h_reg_passageTime_scaleR_bounds_wide_chart
    h_reg_integral_flat_nonneg_of_atom_lt_half h_reg_integral_flat_posPart_le_of_atom_lt_half
    F hexp hatom P hP μ hμ
  exact ⟨hd, hc, regDouble_adjacent_of_short _ hc hm hδ hC hU hshort⟩

end FPPLattice
