/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.PoissonReference
public import LeanPool.SchrodingerPoissonConvergence.RegulatorMode

/-! # The full C19 frequency cube and its low-frequency pole -/

@[expose] public section

namespace C19SchrodingerPoisson

open Filter MeasureTheory Stage1Native Stage1Native.SharedAction
noncomputable section

/-- Three real components of a Fourier momentum. -/
abbrev Momentum := Fin 3 → ℝ

/-- Resolved momentum cube with half-width `π / eps`. -/
def frequencyCube (eps : ℝ) : Set Momentum :=
  {k | ‖k‖ ≤ Real.pi / eps}

/-- C19 spatial Fourier stiffness of the linear regulator row. -/
def regulatorSymbol (k : Momentum) : ℝ :=
  Stage1Native.V2.c19TransportSymbol k

private theorem one_sub_cos_lower {x : ℝ} (hx : |x| ≤ Real.pi) :
    2 * (x / Real.pi) ^ 2 ≤ 1 - Real.cos x := by
  have h : |x / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hs := Real.mul_abs_le_abs_sin h
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
  have he : 2 / Real.pi * (|x| / 2) = |x / Real.pi| := by
    rw [abs_div, abs_of_pos Real.pi_pos]
    ring
  rw [he] at hs
  have hSq := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs, sq_abs] at hSq
  have hCos : Real.cos x = Real.cos (x / 2) ^ 2 - Real.sin (x / 2) ^ 2 := by
    conv_lhs => rw [show x = 2 * (x / 2) by ring, Real.cos_two_mul']
  rw [hCos]
  linarith only [hSq, Real.sin_sq_add_cos_sq (x / 2)]

theorem regulator_symbol_upper (k : Momentum) : regulatorSymbol k ≤ 96 := by
  have hsum : (∑ n : C19Neighbor, normalizedWeight n) = 4 := by
    norm_num [Fin.sum_univ_succ, normalizedWeight, c19Weight, LeanDirac.c19Weight]
  have hrad : LeanEinstein.c19RadialSymbol k ≤ 2 * ∑ n : C19Neighbor, normalizedWeight n := by
    unfold LeanEinstein.c19RadialSymbol
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n _
    have h := Real.neg_one_le_cos (Stage1Native.V2.c19PhaseAngle k n)
    have hw : 0 ≤ normalizedWeight n := div_nonneg (c19_weight_positive n).le (by norm_num)
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (show 1 -
      Real.cos (Stage1Native.V2.c19PhaseAngle k n) ≤ 2 by linarith) hw
  rw [hsum, LeanEinstein.c19_radial_symbol_from_native] at hrad
  unfold regulatorSymbol
  linarith

theorem regulator_symbol_lower (k : Momentum) (hk : ‖k‖ ≤ Real.pi) :
    ‖k‖ ≤ Real.pi * Real.sqrt (regulatorSymbol k) := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _))).2
  intro axis
  let d := compactPositiveFace axis
  have hcoord (j : Fin 3) : c19Coord j d = if j = axis then 1 else 0 := by
    fin_cases axis <;> fin_cases j <;> decide
  have hface : Stage1Native.V2.c19PhaseAngle k d = k axis := by
    unfold Stage1Native.V2.c19PhaseAngle
    simp only [hcoord, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hfaceWeight : normalizedWeight d = 1 / 3 := by
    have hd : d.val = 2 * axis.val := rfl
    unfold normalizedWeight LeanEinstein.V37Substrate.c19Weight LeanDirac.c19Weight
    simp only [hd]
    fin_cases axis <;> norm_num
  have hkaxis : |k axis| ≤ Real.pi := by
    rw [← Real.norm_eq_abs]
    exact ((pi_norm_le_iff_of_nonneg Real.pi_pos.le).1 hk) axis
  have hterm := Finset.single_le_sum
    (f := fun n => normalizedWeight n * (1 - Real.cos (Stage1Native.V2.c19PhaseAngle k n)))
    (fun n _ => mul_nonneg (div_nonneg (c19_weight_positive n).le (by norm_num))
      (sub_nonneg.mpr (Real.cos_le_one _))) (Finset.mem_univ d)
  change normalizedWeight d * (1 - Real.cos (Stage1Native.V2.c19PhaseAngle k d)) ≤
    LeanEinstein.c19RadialSymbol k at hterm
  rw [hface, hfaceWeight, LeanEinstein.c19_radial_symbol_from_native] at hterm
  have hcos := one_sub_cos_lower hkaxis
  have hsmall : (k axis / Real.pi) ^ 2 ≤ regulatorSymbol k := by
    have hs := sq_nonneg (k axis / Real.pi)
    unfold regulatorSymbol
    linarith only [hterm, hcos, hs]
  have hsqrt : |k axis / Real.pi| ≤ Real.sqrt (regulatorSymbol k) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rwa [sq_abs, Real.sq_sqrt ((sq_nonneg _).trans hsmall)]
  rw [abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos] at hsqrt
  simpa [Real.norm_eq_abs, mul_comm] using hsqrt

theorem scaled_regulator_symbol_lower (eps : ℝ) (he : 0 < eps) (k : Momentum)
    (hk : k ∈ frequencyCube eps) :
    ‖k‖ ≤ Real.pi * Real.sqrt (regulatorSymbol (eps • k) / eps ^ 2) := by
  have h : ‖eps • k‖ ≤ Real.pi := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos he, ← le_div_iff₀' he]
    exact hk
  have h' := regulator_symbol_lower (eps • k) h
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos he] at h'
  have hnonneg : 0 ≤ regulatorSymbol (eps • k) := by
    unfold regulatorSymbol Stage1Native.V2.c19TransportSymbol
    exact Finset.sum_nonneg fun n _ =>
      mul_nonneg (c19_weight_positive n).le (Complex.normSq_nonneg _)
  rw [Real.sqrt_div hnonneg, Real.sqrt_sq he.le]
  rw [← mul_div_assoc, le_div_iff₀ he, mul_comm]
  exact h'

private theorem measurable_frequencyCube (eps : ℝ) : MeasurableSet (frequencyCube eps) :=
  isClosed_le continuous_norm continuous_const |>.measurableSet

/-- The bound includes every momentum in a fixed resolved cube. In three
dimensions the squared inverse-frequency majorant is locally integrable. -/
theorem inverse_radius_square_integrable (R : ℝ) :
    IntegrableOn (fun k : Momentum => ‖k‖⁻¹ ^ 2) {k | ‖k‖ ≤ R} := by
  have hdim : Module.finrank ℝ Momentum = 3 := by simp [Momentum]
  have hm : Measurable (fun k : Momentum => ‖k‖⁻¹ ^ 2) := by fun_prop
  have hcompact : IsCompact {k : Momentum | ‖k‖ ≤ R} := by
    simpa only [Metric.closedBall, dist_zero_right] using
      (isCompact_closedBall (0 : Momentum) R)
  apply (locallyIntegrable_of_norm_le_rpow (μ := volume) (E := Momentum)
    (C := 1) (α := 2) (by omega) (by norm_num [hdim]) ?_
      hm.aestronglyMeasurable).integrableOn_isCompact hcompact
  exact Eventually.of_forall fun k => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), one_mul,
      show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _),
      Real.rpow_natCast, inv_pow]

/-- The frequency gap degenerates only through an integrable spatial
majorant. No fixed neighborhood of zero is removed. -/
theorem regulator_mode_inverse_radius {h eps T M : ℝ}
    (hh : 0 < h) (hhmax : h ≤ 1 / 16) (he : 0 < eps) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (k : Momentum) (hk : k ∈ frequencyCube eps) (hk0 : k ≠ 0)
    {u f : ℕ → ℂ}
    (evolves : ∀ j, u (j + 2) =
      (2 - ((h ^ 2 * regulatorSymbol (eps • k) : ℝ) : ℂ)) * u (j + 1) - u j + f j)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0)
    (hf : ∀ j, ‖f j‖ ≤ h ^ 2 * eps ^ 6 * M)
    {n : ℕ} (ht : (n : ℝ) * h * eps ^ 2 ≤ T) :
    ‖u n‖ / eps ^ 2 ≤ (2 * T * Real.pi * eps) * (M / ‖k‖) := by
  let lam := regulatorSymbol (eps • k) / eps ^ 2
  have hidentity : eps ^ 2 * lam = regulatorSymbol (eps • k) := by
    dsimp [lam]
    field_simp
  have hstable : h ^ 2 * (eps ^ 2 * lam) ≤ 2 := by
    rw [hidentity]
    have hs := regulator_symbol_upper (eps • k)
    have ht2 := pow_le_pow_left₀ hh.le hhmax 2
    calc
      _ ≤ h ^ 2 * 96 := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      _ ≤ 2 := by linarith
  have hr : ‖k‖ ≤ Real.pi * Real.sqrt lam := scaled_regulator_symbol_lower eps he k hk
  have hkpos : 0 < ‖k‖ := norm_pos_iff.mpr hk0
  have hl : 0 < lam := by
    by_contra! hn
    rw [Real.sqrt_eq_zero_of_nonpos hn, mul_zero] at hr
    exact (not_lt_of_ge hr) hkpos
  have hroot := Real.sqrt_pos.2 hl
  have hb := regulator_mode_slow_time hh he hl hstable
    (by simpa only [hidentity] using evolves) hu0 hu1 hM hf ht
  calc
    _ ≤ 2 * T * M / Real.sqrt lam * eps := hb
    _ = (2 * T * Real.pi * eps * M) / (Real.pi * Real.sqrt lam) := by
      field_simp [Real.pi_pos.ne', hroot.ne']
    _ ≤ (2 * T * Real.pi * eps * M) / ‖k‖ :=
      div_le_div_of_nonneg_left (by positivity) hkpos hr
    _ = _ := by ring

/-- The rescaled regulator error synthesized from the full Brillouin cube
is of order epsilon on the slow interval. The hypothesis bounds the input
forcing, not the error. The same estimate works for every unit Fourier
phase, hence uniformly at all lattice sites once synthesis is established. -/
theorem regulator_synthesis_slow_time {h eps T : ℝ}
    (hh : 0 < h) (hhmax : h ≤ 1 / 16) (he : 0 < eps) (hT : 0 ≤ T)
    (u f : Momentum → ℕ → ℂ) (M : Momentum → ℝ) (phase : Momentum → ℂ)
    (hM : ∀ k, 0 ≤ M k) (hphase : ∀ k, ‖phase k‖ = 1)
    (hint : Integrable (fun k => M k / ‖k‖))
    (evolves : ∀ k ∈ frequencyCube eps, ∀ j, u k (j + 2) =
      (2 - ((h ^ 2 * regulatorSymbol (eps • k) : ℝ) : ℂ)) * u k (j + 1) - u k j + f k j)
    (hu0 : ∀ k, u k 0 = 0) (hu1 : ∀ k, u k 1 = 0)
    (hf : ∀ k ∈ frequencyCube eps, ∀ j, ‖f k j‖ ≤ h ^ 2 * eps ^ 6 * M k)
    {n : ℕ} (ht : (n : ℝ) * h * eps ^ 2 ≤ T) :
    ‖∫ k in frequencyCube eps, phase k * (u k n / (eps : ℂ) ^ 2)‖ ≤
      2 * T * Real.pi * eps * ∫ k, M k / ‖k‖ := by
  let C := 2 * T * Real.pi * eps
  have hrest : volume.restrict (frequencyCube eps) ≤ volume := Measure.restrict_le_self
  have hmajor : Integrable (fun k => M k / ‖k‖) (volume.restrict (frequencyCube eps)) :=
    hint.mono_measure hrest
  have hpoint : ∀ᵐ k ∂volume.restrict (frequencyCube eps),
      ‖phase k * (u k n / (eps : ℂ) ^ 2)‖ ≤ C * (M k / ‖k‖) := by
    filter_upwards [ae_restrict_mem (measurable_frequencyCube eps),
      ae_restrict_of_ae (Measure.ae_ne volume (0 : Momentum))] with k hk hn
    rw [norm_mul, hphase, one_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos he]
    exact regulator_mode_inverse_radius hh hhmax he hT (hM k) k hk hn
      (evolves k hk) (hu0 k) (hu1 k) (hf k hk) ht
  calc
    _ ≤ ∫ k in frequencyCube eps, C * (M k / ‖k‖) :=
      norm_integral_le_of_norm_le (hmajor.const_mul C) hpoint
    _ ≤ _ := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (by dsimp [C]; positivity)
      exact integral_mono_measure hrest
        (Eventually.of_forall fun k => div_nonneg (hM k) (norm_nonneg _)) hint

end
end C19SchrodingerPoisson
