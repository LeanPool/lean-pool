/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Rank.TransverseModes

/-! Uniform exponential leakage and injectivity for the sinc-powered
trigonometric packet spaces. Fix a, use exponent M+1 and M+1 coefficients. -/

@[expose] public section
noncomputable section
namespace C182Rank
open MeasureTheory Set
open scoped Real ENNReal

/-- Transverse trigonometric polynomial multiplied by the `(M + 1)`-st power of the sinc window. -/
def transversePacket (a : ℝ) (M : ℕ) {J : ℕ} (c : Fin J → ℂ) (y : ℝ) : ℂ :=
  ((sincWindow a y : ℂ)^(M+1)) * transversePoly a c y

/-- Integral of the squared sinc window over the whole transverse line. -/
def transverseMass (a : ℝ) : ℝ := ∫ y, (sincWindow a y)^2

/-- Squared amplitude of the transverse field integrated over `s`. -/
def transverseEnergy (f : ℝ → ℂ) (s : Set ℝ) : ℝ := ∫ y in s, ‖f y‖^2

private theorem packet_point (a : ℝ) (M : ℕ) {J : ℕ} (c : Fin J → ℂ) (y : ℝ) :
    ‖transversePacket a M c y‖^2 =
      (|sincWindow a y|^(2*(M+1))) * ‖transversePoly a c y‖^2 := by
  simp only [transversePacket,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,← pow_mul]
  congr 2
  omega

private theorem packetBound (a : ℝ) (M : ℕ) {J : ℕ} (c : Fin J → ℂ) (y : ℝ)
    (b : ℝ) (hb : |sincWindow a y| ≤ b) :
    ‖transversePacket a M c y‖^2 ≤
      b^(2*M) * ((J:ℝ) * ∑ j, ‖c j‖^2) * (sincWindow a y)^2 := by
  rw [packet_point, show 2*(M+1)=2*M+2 by omega, pow_add, sq_abs]
  have hco : 0 ≤ (J:ℝ) * ∑ j, ‖c j‖^2 := by positivity
  have hpp := pow_le_pow_left₀ (abs_nonneg (sincWindow a y)) hb (2*M)
  calc
    _ = (|sincWindow a y|^(2*M) * ‖transversePoly a c y‖^2) * (sincWindow a y)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hpp (transverse_poly_norm_sq_le c y) (sq_nonneg _) (pow_nonneg ((abs_nonneg
          _).trans hb) _))
      (sq_nonneg _)

theorem transverse_packet_energy_integrable {a : ℝ} (ha : 0 < a) (M : ℕ) {J : ℕ} (c : Fin J → ℂ) :
    Integrable (fun y => ‖transversePacket a M c y‖^2) := by
  apply ((sincWindow_sq_integrable ha).const_mul ((J:ℝ) * ∑ j, ‖c j‖^2)).mono_nonneg
  · apply Continuous.aestronglyMeasurable
    unfold transversePacket transversePoly transverseMode carrier sincWindow
    fun_prop
  · exact ae_of_all _ (fun _ => sq_nonneg _)
  · filter_upwards with y
    simpa only [one_pow,one_mul] using packetBound a M c y 1 (Real.abs_sinc_le_one _)

theorem transverse_core_coercive {a : ℝ} (ha : 0 < a) (M : ℕ) {J : ℕ} (c : Fin J → ℂ) :
    (1/2:ℝ)^(2*(M+1)) * (1/(4*a)) * (∑ j, ‖c j‖^2) ≤
      transverseEnergy (transversePacket a M c) (transverseCore a) := by
  have hI : IntegrableOn (fun y => ‖transversePoly a c y‖^2) (transverseCore a) := by
    apply Continuous.integrableOn_Icc
    unfold transversePoly transverseMode carrier
    fun_prop
  rw [mul_assoc, ← transverse_core_parseval ha, ← integral_const_mul]
  apply integral_mono_ae (hI.const_mul _) (transverse_packet_energy_integrable ha M c).integrableOn
  filter_upwards [(ae_restrict_iff' (show MeasurableSet (transverseCore a) from
      measurableSet_Icc)).mpr (ae_of_all _ (fun _ h => h))] with y hy
  rw [packet_point]
  have h := sincWindow_core ha hy
  have h₀ : 0 ≤ sincWindow a y := by linarith
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by rwa [abs_of_nonneg h₀])
      _) (sq_nonneg _)

theorem transverse_leakage_absolute {a : ℝ} (ha : 0 < a) (M : ℕ) {J : ℕ} (c : Fin J → ℂ) :
    transverseEnergy (transversePacket a M c) (transverseTail a) ≤
      (1/4:ℝ)^(2*M) * ((J:ℝ) * ∑ j, ‖c j‖^2) * transverseMass a := by
  let b := (1/4:ℝ)^(2*M) * ((J:ℝ) * ∑ j, ‖c j‖^2)
  have hb : 0 ≤ b := by positivity
  have hT : MeasurableSet (transverseTail a) := measurableSet_le measurable_const
      continuous_abs.measurable
  have hh : ∀ᵐ y ∂volume.restrict (transverseTail
      a), ‖transversePacket a M c y‖^2 ≤ b * (sincWindow a y)^2 :=
    (ae_restrict_iff' hT).mpr (ae_of_all _ (fun y hy => packetBound a M c y (1/4) (sincWindow_tail
        ha hy)))
  change _ ≤ b * _
  unfold transverseEnergy transverseMass
  calc
    _ ≤ ∫ y in transverseTail a, b * (sincWindow a y)^2 :=
      integral_mono_ae (transverse_packet_energy_integrable ha M c).integrableOn
        ((sincWindow_sq_integrable ha).const_mul b).integrableOn hh
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral (sincWindow_sq_integrable ha) (ae_of_all _ (fun _ => sq_nonneg
            _))) hb

theorem transverse_leakage_relative {a : ℝ} (ha : 0 < a) (M : ℕ) (c : Fin (M + 1) → ℂ) :
    transverseEnergy (transversePacket a M c) (transverseTail a) ≤
      (16*a*transverseMass a) * (1/2:ℝ)^M *
        transverseEnergy (transversePacket a M c) (transverseCore a) := by
  have hmass : 0 ≤ transverseMass a := integral_nonneg fun y => sq_nonneg _
  have hJ : (M:ℝ)+1 ≤ 2^M := by
    clear c
    induction M with
    | zero => norm_num
    | succ n hn =>
      rw [pow_succ, Nat.cast_succ]
      have : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
      linarith
  let Q : ℝ := ∑ j, ‖c j‖^2
  have hQ : 0 ≤ Q := by positivity
  apply (transverse_leakage_absolute ha M c).trans
  calc
    _ ≤ (1/4:ℝ)^(2*M) * ((2:ℝ)^M * Q) * transverseMass a := by
      have hN : ((M+1:ℕ):ℝ) ≤ 2^M := by exact_mod_cast hJ
      gcongr
    _ = (16*a*transverseMass a) * (1/2:ℝ)^M * ((1/2:ℝ)^(2*(M+1)) * (1/(4*a)) * Q) := by
      have h4 : (1/4:ℝ)^(2*M) * 2^M = (1/2:ℝ)^M * (1/2:ℝ)^(2*M) := by
        rw [pow_mul, ← mul_pow, pow_mul, ← mul_pow]
        norm_num
      calc
        _ = ((1/4:ℝ)^(2*M) * 2^M) * Q * transverseMass a := by ring
        _ = _ := by
          rw [h4, show 2*(M+1)=2*M+2 by omega, pow_add]
          ring_nf
          field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (transverse_core_coercive ha M c) (by positivity)

theorem transverse_packets_zero_coeff {a : ℝ} (ha : 0 < a) (M : ℕ) {J : ℕ} (c : Fin J → ℂ)
    (h : transversePacket a M c = 0) : c = 0 := by
  have hh := transverse_core_coercive ha M c
  rw [h,transverseEnergy] at hh
  simp only [Pi.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),integral_zero] at hh
  have hQ := nonpos_of_mul_nonpos_right hh (by positivity : 0 < (1/2:ℝ)^(2*(M+1)) * (1/(4*a)))
  ext j
  have hj := Finset.single_le_sum (f := fun j => ‖c j‖^2) (fun j _ => sq_nonneg ‖c
      j‖) (Finset.mem_univ j)
  have : ‖c j‖^2 = 0 := le_antisymm (hj.trans hQ) (sq_nonneg _)
  exact norm_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using this))

end C182Rank
