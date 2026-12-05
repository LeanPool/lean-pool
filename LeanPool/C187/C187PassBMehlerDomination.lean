/-
Copyright (c) 2026 AbPh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PassBMehlerIntegral
public import LeanPool.C187.C187GaussianDerivativeBound
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Pass B Mehler domination -/

@[expose] public section

namespace C187.PassB.Mehler

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

private theorem density_smooth (s : ℝ) {n : ℕ∞} : ContDiff ℝ n (density s) := by
  unfold density
  fun_prop

private theorem axis_iteratedDeriv (ω t h u : ℝ) (n : ℕ) :
    iteratedDeriv n (fun x => axis ω t x u) h =
      drift ω t ^ n * iteratedDeriv n (density (scale ω t)) (drift ω t * h - u) := by
  change iteratedDeriv n (fun x => density (scale ω t) (drift ω t * x - u)) h = _
  rw [iteratedDeriv_comp_const_mul (f := fun x => density (scale ω t) (x - u))]
  · rw [iteratedDeriv_comp_sub_const]
  · exact (density_smooth _).comp (contDiff_id.sub contDiff_const)

private theorem scale_mono {ω t u : ℝ} (hω : 0 < ω) (htu : t ≤ u) :
    scale ω t ≤ scale ω u := by
  unfold scale
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sub_le_sub_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left htu (neg_nonpos.mpr
      (by positivity)))) 1

private theorem scale_le {ω t : ℝ} (hω : 0 < ω) : scale ω t ≤ (2 * ω)⁻¹ := by
  unfold scale
  rw [← one_div]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_nonneg _)) (by positivity)

private theorem drift_le {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t) : drift ω t ≤ 1 := by
  unfold drift
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- On any positive-time window, bounded starting coordinates give a common
fixed integrable Gaussian envelope for each fixed axis derivative order. -/
theorem axis_iteratedDeriv_envelope {ω ε B : ℝ} (hω : 0 < ω) (hε : 0 < ε)
    (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ t h u : ℝ, ε ≤ t → |h| ≤ B →
      ‖iteratedDeriv n (fun x => axis ω t x u) h‖ ≤
        C * Real.exp (-((2 * ω) / 16) * u ^ 2) := by
  obtain ⟨A, hA, ha⟩ := gaussian_density_iteratedDeriv_bound n
  let S : ℝ := (2 * ω)⁻¹
  let c : ℝ := scale ω ε
  have hc : 0 < c := scale_pos hω hε
  have hS : 0 < S := by dsimp [S]; positivity
  refine ⟨A / (Real.sqrt c) ^ (n + 1) * Real.exp (B ^ 2 / (8 * S)), by positivity, ?_⟩
  intro t h u hεt hh
  have ht : 0 < t := hε.trans_le hεt
  have hs := scale_pos hω ht
  have hsmin : c ≤ scale ω t := scale_mono hω hεt
  have hsmax : scale ω t ≤ S := scale_le hω
  have hd : 0 < drift ω t := Real.exp_pos _
  have hd1 := drift_le hω ht
  let m := drift ω t * h
  have hm : |m| ≤ B := by
    dsimp [m]
    rw [abs_mul, abs_of_pos hd]
    exact (mul_le_of_le_one_left (abs_nonneg _) hd1).trans hh
  have hmb : m ^ 2 ≤ B ^ 2 := sq_le_sq' ((neg_le_neg hm).trans (neg_abs_le m)) ((le_abs_self
      m).trans hm)
  have harg : -(m - u) ^ 2 / (8 * scale ω t) ≤
      B ^ 2 / (8 * S) - u ^ 2 / (16 * S) := by
    calc
      _ ≤ -((m - u) ^ 2 / (8 * S)) := by
        rw [neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))
      _ ≤ _ := by
        rw [show B ^ 2 / (8 * S) - u ^ 2 / (16 * S) =
          (2 * B ^ 2 - u ^ 2) / (16 * S) by ring]
        rw [← neg_div, show -(m - u) ^ 2 / (8 * S) =
          (-(2 * (m - u) ^ 2)) / (16 * S) by ring]
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [sq_nonneg (u - 2 * m)]
  have hfactor : A / (Real.sqrt (scale ω t)) ^ (n + 1) ≤
      A / (Real.sqrt c) ^ (n + 1) :=
    div_le_div_of_nonneg_left hA.le (by positivity)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hsmin) _)
  rw [axis_iteratedDeriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ drift ω
      t ^ n)]
  calc
    _ ≤ |iteratedDeriv n (density (scale ω t)) (m - u)| :=
      mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hd.le hd1)
    _ ≤ A / (Real.sqrt (scale ω t)) ^ (n + 1) *
        Real.exp (-(m - u) ^ 2 / (8 * scale ω t)) := ha _ hs _
    _ ≤ A / (Real.sqrt c) ^ (n + 1) *
        Real.exp (B ^ 2 / (8 * S) - u ^ 2 / (16 * S)) :=
      mul_le_mul hfactor (Real.exp_le_exp.mpr harg) (by positivity) (by positivity)
    _ = _ := by
      rw [sub_eq_add_neg, Real.exp_add]
      have he : -(u ^ 2 / (16 * S)) = -(2 * ω / 16) * u ^ 2 := by
        dsimp [S]
        field_simp
      rw [he]
      ring

/-- Axis product giving the exact derivatives in the two starting coordinates. -/
def kernelJet (ωx ωy t h z : ℝ) (j k : ℕ) (p : ℝ × ℝ) : ℝ :=
  iteratedDeriv j (fun x => axis ωx t x p.1) h *
  iteratedDeriv k (fun y => axis ωy t y p.2) z

/-- Positive-time envelope on compact displacement sets, separated in the
two endpoint coordinates. The order can be chosen independently on each axis. -/
theorem kernelJet_envelope {ωx ωy ε Bx By : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (he : 0 < ε) (j k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t h z : ℝ, ε ≤ t → |h| ≤ Bx → |z| ≤ By → ∀ p : ℝ × ℝ,
      ‖kernelJet ωx ωy t h z j k p‖ ≤
        C * (Real.exp (-((2 * ωx) / 16) * p.1 ^ 2) * Real.exp (-((2 * ωy) / 16) * p.2 ^ 2)) := by
  obtain ⟨X, hX, bx⟩ := axis_iteratedDeriv_envelope (B := Bx) hx he j
  obtain ⟨Y, hY, by'⟩ := axis_iteratedDeriv_envelope (B := By) hy he k
  refine ⟨X * Y, by positivity, fun t h z ht hh hz p => ?_⟩
  rw [kernelJet, norm_mul, mul_mul_mul_comm]
  exact mul_le_mul (bx t h p.1 ht hh) (by' t z p.2 ht hz) (norm_nonneg _) (by positivity)

private theorem kernelJet_continuous (ωx ωy t h z : ℝ) (j k : ℕ) :
    Continuous (kernelJet ωx ωy t h z j k) := by
  unfold kernelJet
  simp_rw [axis_iteratedDeriv]
  have hx := (density_smooth (scale ωx t) (n := j)).continuous_iteratedDeriv' j
  have hy := (density_smooth (scale ωy t) (n := k)).continuous_iteratedDeriv' k
  exact (continuous_const.mul (hx.comp (continuous_const.sub continuous_fst))).mul
    (continuous_const.mul (hy.comp (continuous_const.sub continuous_snd)))

private theorem kernelJet_integrable_product {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t) (h z : ℝ) (j k : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) {M : ℝ} (_hM : 0 ≤ M)
    (hbound : ∀ p, ‖f p‖ ≤ M) :
    Integrable (fun p => kernelJet ωx ωy t h z j k p * f p) := by
  obtain ⟨C, hC, hEnv⟩ := kernelJet_envelope (Bx := |h|) (By := |z|) hx hy ht j k
  have hGaussian : Integrable (fun p : ℝ × ℝ =>
      Real.exp (-((2 * ωx) / 16) * p.1 ^ 2) * Real.exp (-((2 * ωy) / 16) * p.2 ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * ωx / 16)).mul_prod
      (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * ωy / 16))
  refine Integrable.mono' (hGaussian.const_mul (M * C))
    (((kernelJet_continuous ωx ωy t h z j k).measurable.mul hf).aestronglyMeasurable) ?_
  filter_upwards [] with p
  rw [norm_mul, mul_comm M, mul_assoc, mul_comm M, ← mul_assoc]
  exact mul_le_mul (hEnv t h z le_rfl le_rfl le_rfl p) (hbound p) (norm_nonneg _) (by positivity)

private theorem kernelJet_axis_x_hasDerivAt (ωx ωy t h z : ℝ) (j k : ℕ) (p : ℝ × ℝ) :
    HasDerivAt (fun x => kernelJet ωx ωy t x z j k p)
      (kernelJet ωx ωy t h z (j + 1) k p) h := by
  have hc : ContDiff ℝ (j + 1 : ℕ) (fun x => axis ωx t x p.1) := by
    unfold axis
    exact (density_smooth _).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  unfold kernelJet
  rw [iteratedDeriv_succ (n := j)]
  exact (((hc.differentiable_iteratedDeriv' j) h).hasDerivAt.mul_const _)

private theorem kernelJet_axis_y_hasDerivAt (ωx ωy t h z : ℝ) (j k : ℕ) (p : ℝ × ℝ) :
    HasDerivAt (fun y => kernelJet ωx ωy t h y j k p)
      (kernelJet ωx ωy t h z j (k + 1) p) z := by
  have hc : ContDiff ℝ (k + 1 : ℕ) (fun y => axis ωy t y p.2) := by
    unfold axis
    exact (density_smooth _).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  unfold kernelJet
  rw [iteratedDeriv_succ (n := k)]
  exact (((hc.differentiable_iteratedDeriv' k) z).hasDerivAt.const_mul _)

/-- The separated Gaussian majorant supplies the actual local displacement
differentiation controls for all derivative orders on either axis. -/
theorem kernelJet_localControl {ωx ωy t : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ p, ‖f p‖ ≤ M)
    (h z : ℝ) (j k : ℕ) :
    Nonempty (LocalIntegralControl (fun x p => kernelJet ωx ωy t x z j k p * f p) h) ∧
    Nonempty (LocalIntegralControl (fun y p => kernelJet ωx ωy t h y j k p * f p) z) := by
  have hGaussian : Integrable (fun p : ℝ × ℝ =>
      Real.exp (-((2 * ωx) / 16) * p.1 ^ 2) * Real.exp (-((2 * ωy) / 16) * p.2 ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * ωx / 16)).mul_prod
      (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * ωy / 16))
  have hMeas (x y : ℝ) (m n : ℕ) :
      AEStronglyMeasurable (fun p => kernelJet ωx ωy t x y m n p * f p) :=
    (((kernelJet_continuous ωx ωy t x y m n).measurable.mul hf).aestronglyMeasurable)
  constructor
  · obtain ⟨C, hC, hb⟩ := kernelJet_envelope (Bx := |h| + 1) (By := |z|) hx hy ht (j + 1) k
    have hEq (x : ℝ) (p : ℝ × ℝ) :
        deriv (fun y => kernelJet ωx ωy t y z j k p * f p) x =
          kernelJet ωx ωy t x z (j + 1) k p * f p :=
      ((kernelJet_axis_x_hasDerivAt ωx ωy t x z j k p).mul_const (f p)).deriv
    refine ⟨⟨Metric.ball h 1, Metric.ball_mem_nhds _ zero_lt_one, _,
      hGaussian.const_mul (M * C), Eventually.of_forall (fun x => hMeas x z j k),
      kernelJet_integrable_product hx hy ht h z j k hf hM hbound, ?_, ?_⟩⟩
    · simpa only [hEq] using hMeas h z (j + 1) k
    · filter_upwards [] with p x hx'
      have hdist : |x - h| < 1 := by simpa [Real.dist_eq] using hx'
      have hcx : |x| ≤ |h| + 1 := by linarith [abs_sub_abs_le_abs_sub x h]
      rw [hEq, norm_mul]
      calc
        _ ≤ (C * _) * M := mul_le_mul (hb t x z le_rfl hcx le_rfl p) (hbound p)
          (norm_nonneg _) (by positivity)
        _ = _ := by ring
  · obtain ⟨C, hC, hb⟩ := kernelJet_envelope (Bx := |h|) (By := |z| + 1) hx hy ht j (k + 1)
    have hEq (y : ℝ) (p : ℝ × ℝ) :
        deriv (fun a => kernelJet ωx ωy t h a j k p * f p) y =
          kernelJet ωx ωy t h y j (k + 1) p * f p :=
      ((kernelJet_axis_y_hasDerivAt ωx ωy t h y j k p).mul_const (f p)).deriv
    refine ⟨⟨Metric.ball z 1, Metric.ball_mem_nhds _ zero_lt_one, _,
      hGaussian.const_mul (M * C), Eventually.of_forall (fun y => hMeas h y j k),
      kernelJet_integrable_product hx hy ht h z j k hf hM hbound, ?_, ?_⟩⟩
    · simpa only [hEq] using hMeas h z j (k + 1)
    · filter_upwards [] with p y hy'
      have hdist : |y - z| < 1 := by simpa [Real.dist_eq] using hy'
      have hcy : |y| ≤ |z| + 1 := by linarith [abs_sub_abs_le_abs_sub y z]
      rw [hEq, norm_mul]
      calc
        _ ≤ (C * _) * M := mul_le_mul (hb t h y le_rfl le_rfl hcy p) (hbound p)
          (norm_nonneg _) (by positivity)
        _ = _ := by ring

private theorem kernel_time_deriv_jet {ωx ωy t : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    (ht : 0 < t) (h z : ℝ) (p : ℝ × ℝ) :
    deriv (fun τ => kernel ωx ωy τ h z p.1 p.2) t =
      kernelJet ωx ωy t h z 2 0 p + kernelJet ωx ωy t h z 0 2 p
        - ωx * h * kernelJet ωx ωy t h z 1 0 p - ωy * z * kernelJet ωx ωy t h z 0 1 p := by
  have h2 (F : ℝ → ℝ) : iteratedDeriv 2 F = deriv (deriv F) := by
    rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
  rw [(kernel_backward hx hy ht h z p.1 p.2).deriv]
  simp only [kernelJet, kernel, iteratedDeriv_zero, iteratedDeriv_one, h2,
    deriv_mul_const_field', deriv_const_mul_field']

/-- On a time neighborhood bounded away from zero, the kernel equation converts
the time derivative into four terms covered by the spatial Gaussian envelopes. -/
theorem kernel_time_localControl {ωx ωy t : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ p, ‖f p‖ ≤ M) (h z : ℝ) :
    Nonempty (LocalIntegralControl (fun τ p => kernel ωx ωy τ h z p.1 p.2 * f p) t) := by
  let ε := t / 2
  have he : 0 < ε := by dsimp [ε]; positivity
  have het : ε < t := by dsimp [ε]; linarith
  let g := fun p : ℝ × ℝ =>
    Real.exp (-((2 * ωx) / 16) * p.1 ^ 2) * Real.exp (-((2 * ωy) / 16) * p.2 ^ 2)
  have hg : Integrable g :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * ωx / 16)).mul_prod
      (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * ωy / 16))
  obtain ⟨Ax, hAx, bx⟩ := kernelJet_envelope (Bx := |h|) (By := |z|) hx hy he 1 0
  obtain ⟨Ay, hAy, by'⟩ := kernelJet_envelope (Bx := |h|) (By := |z|) hx hy he 0 1
  obtain ⟨Bx, hBx, cx⟩ := kernelJet_envelope (Bx := |h|) (By := |z|) hx hy he 2 0
  obtain ⟨By, hBy, cy⟩ := kernelJet_envelope (Bx := |h|) (By := |z|) hx hy he 0 2
  let C := Bx + By + ‖ωx * h‖ * Ax + ‖ωy * z‖ * Ay
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have h00 (τ : ℝ) (p : ℝ × ℝ) : kernelJet ωx ωy τ h z 0 0 p = kernel ωx ωy τ h z p.1 p.2 := by
    simp only [kernelJet, kernel, iteratedDeriv_zero]
  have hEq (τ : ℝ) (hτ : 0 < τ) (p : ℝ × ℝ) :
      deriv (fun a => kernel ωx ωy a h z p.1 p.2 * f p) τ =
        (kernelJet ωx ωy τ h z 2 0 p + kernelJet ωx ωy τ h z 0 2 p
          - ωx * h * kernelJet ωx ωy τ h z 1 0 p - ωy * z * kernelJet ωx ωy τ h z 0 1 p) * f p := by
    rw [deriv_mul_const_field, kernel_time_deriv_jet hx hy hτ]
  refine ⟨⟨Ioi ε, Ioi_mem_nhds het, _, hg.const_mul (C * M), ?_, ?_, ?_, ?_⟩⟩
  · exact Eventually.of_forall fun τ => by
      simp_rw [← h00]
      exact ((kernelJet_continuous ωx ωy τ h z 0 0).measurable.mul hf).aestronglyMeasurable
  · simpa only [h00] using kernelJet_integrable_product hx hy ht h z 0 0 hf hM hbound
  · simp_rw [hEq t ht]
    apply Measurable.aestronglyMeasurable
    have hmeas (j k : ℕ) := (kernelJet_continuous ωx ωy t h z j k).measurable
    have hadd := (hmeas 2 0).add (hmeas 0 2)
    have hcoefx : Measurable (fun _ : ℝ × ℝ => ωx * h) := measurable_const
    have hcoefy : Measurable (fun _ : ℝ × ℝ => ωy * z) := measurable_const
    have hsubx := hadd.sub (hcoefx.mul (hmeas 1 0))
    have hsuby := hsubx.sub (hcoefy.mul (hmeas 0 1))
    exact hsuby.mul hf
  · filter_upwards [] with p τ hτ
    have hl : ε ≤ τ := le_of_lt hτ
    rw [hEq τ (he.trans hτ), norm_mul]
    have hg0 : 0 ≤ g p := by dsimp [g]; positivity
    have hTerm (A B D E a b : ℝ) : ‖A + B - a * D - b * E‖ ≤
        ‖A‖ + ‖B‖ + ‖a‖ * ‖D‖ + ‖b‖ * ‖E‖ := by
      calc
        _ ≤ ‖A + B - a * D‖ + ‖b * E‖ := norm_sub_le _ _
        _ ≤ ‖A + B‖ + ‖a * D‖ + ‖b * E‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ ‖A‖ + ‖B‖ + ‖a * D‖ + ‖b * E‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
        _ = _ := by rw [norm_mul, norm_mul]
    calc
      _ ≤ (C * g p) * M := by
        refine mul_le_mul ((hTerm _ _ _ _ _ _).trans ?_) (hbound p) (norm_nonneg _)
          (mul_nonneg hC hg0)
        calc
          _ ≤ (Bx * g p) + (By * g p) + ‖ωx * h‖ * (Ax * g p) + ‖ωy * z‖ * (Ay * g p) :=
            add_le_add (add_le_add (add_le_add (cx τ h z hl le_rfl le_rfl p)
              (cy τ h z hl le_rfl le_rfl p))
              (mul_le_mul_of_nonneg_left (bx τ h z hl le_rfl le_rfl p) (norm_nonneg _)))
              (mul_le_mul_of_nonneg_left (by' τ h z hl le_rfl le_rfl p) (norm_nonneg _))
          _ = _ := by dsimp [C]; ring
      _ = _ := by ring

/-- Backward evolution of the normalized Mehler convolution for bounded measurable endpoint data. -/
theorem applyKernel_backward_of_bounded {ωx ωy t : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    (ht : 0 < t) {f : ℝ × ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ p, ‖f p‖ ≤ M) (h z : ℝ) :
    HasDerivAt (fun τ => applyKernel ωx ωy f τ h z)
      (generator ωx ωy (applyKernel ωx ωy f t) h z) t := by
  apply applyKernel_backward hx hy ht
  · exact Classical.choice (kernel_time_localControl hx hy ht hf hM hbound h z)
  · intro x
    exact Classical.choice (by simpa only [kernelJet, kernel, iteratedDeriv_zero] using
      (kernelJet_localControl hx hy ht hf hM hbound x z 0 0).1)
  · intro y
    exact Classical.choice (by simpa only [kernelJet, kernel, iteratedDeriv_zero] using
      (kernelJet_localControl hx hy ht hf hM hbound h y 0 0).2)
  · exact Classical.choice (by simpa only [kernelJet, kernel, iteratedDeriv_zero, iteratedDeriv_one,
      deriv_mul_const_field'] using (kernelJet_localControl hx hy ht hf hM hbound h z 1 0).1)
  · exact Classical.choice (by simpa only [kernelJet, kernel, iteratedDeriv_zero, iteratedDeriv_one,
      deriv_mul_const_field', deriv_const_mul_field'] using
      (kernelJet_localControl hx hy ht hf hM hbound h z 0 1).2)

end

end C187.PassB.Mehler
