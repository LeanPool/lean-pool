/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Rank.TransverseModes
public import Mathlib.Analysis.Convolution

/-! Build the sinc power from actual compact-frequency box convolutions.
All support, L¹ and L² certificates concern the constructed amplitudes. -/

@[expose] public section
noncomputable section
namespace C182Rank
open MeasureTheory FourierTransform Set
open scoped FourierTransform Convolution Real ENNReal

/-- Convolution on the real frequency axis using complex multiplication. -/
def frequencyConvolution (f g : ℝ → ℂ) : ℝ → ℂ :=
  f ⋆[ContinuousLinearMap.mul ℂ ℂ] g

theorem inverse_convolution_carrier {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (y : ℝ) :
    (𝓕⁻ (frequencyConvolution f g) : ℝ → ℂ) y =
      (𝓕⁻ f : ℝ → ℂ) y * (𝓕⁻ g : ℝ → ℂ) y := by
  simp only [Real.fourierInv_eq', Real.inner_apply, smul_eq_mul,← mul_assoc]
  let k : ℝ → ℂ := fun t => carrier t y
  have hk (x : ℝ) : ‖k x‖ = 1 := carrier_norm x y
  have hM : Continuous k := by unfold k carrier; fun_prop
  change (∫ x, k x * ∫ t, f t * g (x-t)) = (∫ t, k t * f t) * ∫ u, k u * g u
  have hprod : Integrable (fun p : ℝ × ℝ => k p.1 * (f p.2 * g (p.1-p.2)))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have hp := hf.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hg
    apply hp.bdd_mul (c := 1)
    · exact (hM.comp continuous_fst).aestronglyMeasurable
    · filter_upwards with p
      simp [hk]
  calc
    _ = ∫ x, ∫ t, k x * (f t * g (x-t)) := by simp only [integral_const_mul]
    _ = ∫ t, ∫ x, k x * (f t * g (x-t)) := integral_integral_swap hprod
    _ = ∫ t, ∫ u, k (u+t) * (f t * g u) := by
      apply integral_congr_ae
      filter_upwards with t
      simpa only [sub_add_cancel, add_sub_cancel_right] using
        (integral_sub_right_eq_self (μ := volume) (fun u => k (u+t) * (f t * g u)) t)
    _ = _ := by
      have he (t u : ℝ) : k (u+t) * (f t * g u) = (k t * f t) * (k u * g u) := by
        rw [show k (u+t) = k u * k t from (carrier_mul u t y).symm]
        ring
      simp_rw [he,integral_const_mul,integral_mul_const]

theorem frequency_convolution_support {a b : ℝ} {f g : ℝ → ℂ}
    (hf : ∀ x ∉ Icc (-a) a, f x = 0) (hg : ∀ x ∉ Icc (-b) b, g x = 0) :
    ∀ x ∉ Icc (-(a+b)) (a+b), frequencyConvolution f g x = 0 := by
  intro x hx
  change (∫ t, f t * g (x-t)) = 0
  rw [← integral_zero ℝ ℂ]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Icc (-a) a
  · have hnt : x-t ∉ Icc (-b) b := by
      intro hy
      apply hx
      exact ⟨by linarith [ht.1,hy.1], by linarith [ht.2,hy.2]⟩
    rw [hg _ hnt, mul_zero]
  · rw [hf _ ht, zero_mul]

theorem frequency_convolution_L1 {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (frequencyConvolution f g) := hf.integrable_convolution _ hg

theorem sinc_box_convolution_L2 {f : ℝ → ℂ} (hf : Integrable f) (a : ℝ) :
    MemLp (frequencyConvolution f (sincBox a)) 2 := by
  let q := frequencyConvolution f (sincBox a)
  let C : ℝ := ‖((2*a:ℝ):ℂ)⁻¹‖
  have hbox (x : ℝ) : ‖sincBox a x‖ ≤ C := by
    unfold sincBox
    by_cases hx : x ∈ Icc (-a) a <;> simp [hx,C]
  have hI : Integrable q := frequency_convolution_L1 hf (sincBox_L1 a)
  have hb (x : ℝ) : ‖q x‖ ≤ C * ∫ t, ‖f t‖ := by
    change ‖∫ t, f t * sincBox a (x-t)‖ ≤ _
    apply (norm_integral_le_integral_norm _).trans
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _)) (hf.norm.const_mul C)
    filter_upwards with t
    rw [norm_mul,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hbox _) (norm_nonneg _)
  apply (memLp_two_iff_integrable_sq_norm hI.aestronglyMeasurable).mpr
  apply (hI.norm.const_mul (C * ∫ t, ‖f t‖)).mono_nonneg (hI.aestronglyMeasurable.norm.pow 2)
  · exact ae_of_all _ (fun _ => sq_nonneg _)
  · filter_upwards with x
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

/-- The `M + 1`-fold convolution of the sinc frequency box with itself. -/
def powerAmplitude (a : ℝ) : ℕ → ℝ → ℂ
  | 0 => sincBox a
  | M+1 => frequencyConvolution (powerAmplitude a M) (sincBox a)

theorem powerAmplitude_L1 (a : ℝ) (M : ℕ) : Integrable (powerAmplitude a M) := by
  induction M with
  | zero => exact sincBox_L1 a
  | succ M h => exact frequency_convolution_L1 h (sincBox_L1 a)

theorem powerAmplitude_L2 (a : ℝ) (M : ℕ) : MemLp (powerAmplitude a M) 2 := by
  cases M with
  | zero => exact sincBox_L2 a
  | succ M => exact sinc_box_convolution_L2 (powerAmplitude_L1 a M) a

theorem powerAmplitude_support (a : ℝ) (M : ℕ) :
    ∀ x ∉ Icc (-(a*(M+1))) (a*(M+1)), powerAmplitude a M x = 0 := by
  induction M with
  | zero => simpa [powerAmplitude] using sincBox_zeros a
  | succ M h =>
    have hA : a*((M:ℝ)+1)+a = a*((M+1:ℕ)+1) := by push_cast; ring
    simpa only [hA, powerAmplitude, Nat.cast_succ] using
      frequency_convolution_support h (sincBox_zeros a)

theorem powerAmplitude_inverse {a : ℝ} (ha : 0 < a) (M : ℕ) (y : ℝ) :
    (𝓕⁻ (powerAmplitude a M) : ℝ → ℂ) y = (sincWindow a y : ℂ)^(M+1) := by
  induction M with
  | zero => simpa [powerAmplitude] using sincBox_inverse ha y
  | succ M hh =>
    rw [powerAmplitude, inverse_convolution_carrier (powerAmplitude_L1 a M) (sincBox_L1 a),
      hh,sincBox_inverse ha]
    rfl

end C182Rank
