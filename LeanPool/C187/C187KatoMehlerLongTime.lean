/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187KatoMehlerDerivative
public import LeanPool.C187.C187KatoPositiveTime

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! The printed differentiated rough response has a uniform long-time tail. -/

@[expose] public section

namespace C187.PassB

open Filter MeasureTheory Set Mehler
open scoped ENNReal Topology

noncomputable section

/-- The absolute Eq. (19) integrand at one time and displacement. -/
def absoluteMehlerResponseIntegrand (ωx ωy δ : ℝ) (k : ℕ)
    (w : KatoPlane → ℝ) (t : ℝ) (a : KatoPlane) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (Real.exp (-δ * t) * scale ωx t ^ k *
    |mehlerMixedGaussianDerivative k (scale ωx t) (scale ωy t)
      (mehlerCenter ωx ωy t a - p)|) * ENNReal.ofReal |w p|

private theorem scale_le_limit {ω t : ℝ} (hω : 0 < ω) : scale ω t ≤ (2 * ω)⁻¹ := by
  unfold scale
  rw [← one_div]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_nonneg _)) (by positivity)

private theorem scale_monotone {ω : ℝ} (hω : 0 < ω) : Monotone (scale ω) := by
  intro t u htu
  unfold scale
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sub_le_sub_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left htu (neg_nonpos.mpr (by positivity)))) 1

private theorem axis_derivative_le_fixed_gaussian (n : ℕ) {ω ε S : ℝ}
    (hω : 0 < ω) (hε : 0 < ε) (hS : 2 * (2 * ω)⁻¹ ≤ S) :
    ∃ A : ℝ, 0 < A ∧ ∀ t ≥ ε, ∀ q : ℝ,
      |iteratedDeriv n (density (scale ω t)) q| ≤ A * Real.exp (-(q ^ 2) / (4 * S)) := by
  obtain ⟨C, hC, hbound⟩ := gaussian_density_iteratedDeriv_bound n
  have hsε := scale_pos hω hε
  let A := C / (Real.sqrt (scale ω ε)) ^ (n + 1)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hA, fun t ht q => ?_⟩
  have hs := scale_pos hω (hε.trans_le ht)
  have hsmin := scale_monotone hω ht
  have hvar : 8 * scale ω t ≤ 4 * S := by
    linarith [scale_le_limit (t := t) hω]
  have hfactor : C / (Real.sqrt (scale ω t)) ^ (n + 1) ≤ A :=
    div_le_div_of_nonneg_left hC.le (by positivity)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hsmin) _)
  have hexp : Real.exp (-(q ^ 2) / (8 * scale ω t)) ≤ Real.exp (-(q ^ 2) / (4 * S)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hvar
  exact (hbound _ hs q).trans (mul_le_mul hfactor hexp (by positivity) hA.le)

/-- Once time stays away from zero, the exact unattenuated mixed Gaussian jet
is bounded by a single widened isotropic heat profile, uniformly to infinity.
This uses the endpoint scales directly, so no inverse drift factor occurs. -/
theorem mehlerMixedGaussianDerivative_le_fixed_heat (k : ℕ) {ωx ωy ε : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (hε : 0 < ε) :
    ∃ S : ℝ, 0 < S ∧ ∃ A : ℝ≥0∞, A < ∞ ∧ ∀ t ≥ ε, ∀ q : KatoPlane,
      ENNReal.ofReal |mehlerMixedGaussianDerivative k (scale ωx t) (scale ωy t) q| ≤
        A * relativeHeat S q := by
  let S : ℝ := 2 * max (2 * ωx)⁻¹ (2 * ωy)⁻¹
  have hSx : 2 * (2 * ωx)⁻¹ ≤ S := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have hSy : 2 * (2 * ωy)⁻¹ ≤ S := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hS : 0 < S := lt_of_lt_of_le (by positivity) hSx
  obtain ⟨A, hA, ha⟩ := axis_derivative_le_fixed_gaussian k hx hε hSx
  obtain ⟨B, hB, hb⟩ := axis_derivative_le_fixed_gaussian 2 hy hε hSy
  refine ⟨S, hS, ENNReal.ofReal (A * B * (4 * Real.pi * S)), ENNReal.ofReal_lt_top,
    fun t ht q => ?_⟩
  unfold relativeHeat mehlerMixedGaussianDerivative
  rw [abs_mul, ← ENNReal.ofReal_mul (by positivity : 0 ≤ A * B * (4 * Real.pi * S))]
  apply ENNReal.ofReal_le_ofReal
  have harg : -(q.1 ^ 2 + q.2 ^ 2) / (4 * S) =
      -(q.1 ^ 2) / (4 * S) + -(q.2 ^ 2) / (4 * S) := by ring
  rw [harg, Real.exp_add]
  have hfac : A * B * (4 * Real.pi * S) * ((4 * Real.pi * S)⁻¹) = A * B := by
    rw [mul_assoc, mul_inv_cancel₀ (by positivity : 4 * Real.pi * S ≠ 0), mul_one]
  rw [← mul_assoc, hfac, mul_mul_mul_comm]
  exact mul_le_mul (ha t ht q.1) (hb t ht q.2) (abs_nonneg _) (by positivity)

private theorem lintegral_positiveTime_exponential {δ : ℝ} (hδ : 0 < δ) (T : ℝ) :
    (∫⁻ t in Ioi T, ENNReal.ofReal (Real.exp (-δ * t))) =
      ENNReal.ofReal (Real.exp (-δ * T) / δ) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) T) (ae_of_all _ fun _ => Real.exp_nonneg _),
    integral_exp_mul_Ioi (neg_lt_zero.mpr hδ) T]
  congr 1
  ring

/-- A uniform bound on one fixed heat average gives the printed quantitative
long-time estimate with exact damping. It holds for every displacement. -/
theorem absoluteMehlerResponse_long_tail_of_heat_bound (k : ℕ) {ωx ωy δ ε : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ S : ℝ, 0 < S ∧ ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ (w : KatoPlane → ℝ), Measurable w → ∀ B : ℝ≥0∞,
      (∀ b, pairHeatAverage w S b ≤ B) → ∀ T ≥ ε, ∀ a : KatoPlane,
      (∫⁻ t in Ioi T, absoluteMehlerResponseIntegrand ωx ωy δ k w t a) ≤
        (C * B) * ENNReal.ofReal (Real.exp (-δ * T) / δ) := by
  obtain ⟨S, hS, A, hA, hbound⟩ := mehlerMixedGaussianDerivative_le_fixed_heat k hx hy hε
  let C := ENNReal.ofReal ((2 * ωx)⁻¹ ^ k) * A
  have hC : C < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA
  refine ⟨S, hS, C, hC, fun w hw B hB T hT a => ?_⟩
  have hstep (t : ℝ) (ht : T < t) :
      absoluteMehlerResponseIntegrand ωx ωy δ k w t a ≤
        ENNReal.ofReal (Real.exp (-δ * t)) * (C * B) := by
    have htε := hT.trans ht.le
    let b := mehlerCenter ωx ωy t a
    let E := ENNReal.ofReal (Real.exp (-δ * t))
    have hm : Measurable (fun p => relativeHeat S (b - p) * ENNReal.ofReal |w p|) := by
      unfold relativeHeat
      fun_prop
    have hs : ENNReal.ofReal (scale ωx t ^ k) ≤ ENNReal.ofReal ((2 * ωx)⁻¹ ^ k) :=
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (scale_pos hx (hε.trans_le htε)).le
        (scale_le_limit hx) k)
    calc
      _ ≤ ∫⁻ p, (E * C) * (relativeHeat S (b - p) * ENNReal.ofReal |w p|) := by
        apply lintegral_mono
        intro p
        change ENNReal.ofReal (Real.exp (-δ * t) * scale ωx t ^ k *
          |mehlerMixedGaussianDerivative k (scale ωx t) (scale ωy t) (b - p)|) *
            ENNReal.ofReal |w p| ≤
            (E * C) * (relativeHeat S (b - p) * ENNReal.ofReal |w p|)
        rw [mul_assoc, ENNReal.ofReal_mul (Real.exp_nonneg _),
          ENNReal.ofReal_mul (pow_nonneg (scale_pos hx (hε.trans_le htε)).le _)]
        dsimp only [E, C]
        calc
          _ ≤ ENNReal.ofReal (Real.exp (-δ * t)) *
              (ENNReal.ofReal ((2 * ωx)⁻¹ ^ k) * (A * relativeHeat S (b - p))) *
                ENNReal.ofReal |w p| :=
            mul_le_mul_left (mul_le_mul_right (mul_le_mul' hs (hbound t htε (b - p))) _) _
          _ = _ := by ac_rfl
      _ = (E * C) * pairHeatAverage w S b := lintegral_const_mul _ hm
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_right (mul_le_mul_right (hB b) C) E
  calc
    _ ≤ ∫⁻ t in Ioi T, ENNReal.ofReal (Real.exp (-δ * t)) * (C * B) :=
      setLIntegral_mono' measurableSet_Ioi (fun t ht => hstep t ht)
    _ = _ := by
      rw [lintegral_mul_const _ (by fun_prop), lintegral_positiveTime_exponential hδ, mul_comm]

/-- Global absolute planar Kato control gives a vanishing uniform long-time
tail for the literal signed-response majorant, even over all displacements. -/
theorem tendsto_uniform_absolute_response_long_time {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) (k : ℕ)
    {ωx ωy δ : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) (hδ : 0 < δ) :
    Tendsto (fun T : ℝ => ⨆ a : KatoPlane,
      ∫⁻ t in Ioi T, absoluteMehlerResponseIntegrand ωx ωy δ k w t a) atTop (𝓝 0) := by
  obtain ⟨S, hS, C, hC, hbound⟩ :=
    absoluteMehlerResponse_long_tail_of_heat_bound k hx hy hδ zero_lt_one
  obtain ⟨B, hB, hHeat⟩ := uniform_pairHeatAverage_at_positive_times hw hKato hS
  have hExp : Tendsto (fun T : ℝ => Real.exp (-δ * T)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ))
  have hR : Tendsto (fun T : ℝ => Real.exp (-δ * T) / δ) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, zero_mul] using hExp.mul_const δ⁻¹
  have hE := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hR
  change Tendsto (fun T : ℝ => ENNReal.ofReal (Real.exp (-δ * T) / δ))
    atTop (𝓝 (ENNReal.ofReal 0)) at hE
  rw [ENNReal.ofReal_zero] at hE
  have hCB := (ENNReal.mul_lt_top hC hB).ne
  have hu : Tendsto (fun T : ℝ => (C * B) * ENNReal.ofReal (Real.exp (-δ * T) / δ))
      atTop (𝓝 0) := by
    have H := ((ENNReal.continuous_const_mul hCB).tendsto (0 : ℝ≥0∞)).comp hE
    change Tendsto (fun T : ℝ => (C * B) * ENNReal.ofReal (Real.exp (-δ * T) / δ))
      atTop (𝓝 ((C * B) * 0)) at H
    simpa only [mul_zero] using H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  apply iSup_le
  intro a
  exact hbound w hw B (hHeat S le_rfl) T hT a

end
end C187.PassB
