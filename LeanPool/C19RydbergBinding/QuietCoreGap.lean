/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19RydbergBinding.QuietFeedback

/-! # The local matter gap at the point source -/

@[expose] public section

namespace Rydberg.Quiet

open Stage1Native Stage1Native.SharedAction LeanEinstein LeanEinstein.Stage2
open LeanEinstein.V37WeakSourceBalance
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

private theorem frequency_cos_zero (n : ℤ) (hn : n ≠ 0) :
    (∫ x in c19FrequencyInterval, Real.cos ((n : ℝ) * x)) = 0 := by
  have side : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have boundary : Icc (-Real.pi) Real.pi =ᵐ[volume] Ioc (-Real.pi) Real.pi :=
    Ioc_ae_eq_Icc.symm
  rw [c19FrequencyInterval, setIntegral_congr_set boundary, ← intervalIntegral.integral_of_le side]
  have dn (x : ℝ) : HasDerivAt (fun y => Real.sin ((n : ℝ) * y) / (n : ℝ))
      (Real.cos ((n : ℝ) * x)) x := by
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    convert ((Real.hasDerivAt_sin _).comp x ((hasDerivAt_id x).const_mul (n : ℝ))).div_const
      (n : ℝ) using 1
    · rfl
    · simp only [id_eq]
      field_simp [hnR]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dn x)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    mul_neg, Real.sin_neg, Real.sin_int_mul_pi]
  simp

private theorem mean_cos_defect (n : ℤ) (hn : n ≠ 0) :
    (∫ p in c19FrequencySquare, (1 - (Real.cos ((n : ℝ) * p.1)) ^ 2) / 12) =
      (2 * Real.pi) ^ 2 / 24 := by
  have identity (p : ℝ × ℝ) :
      (1 - (Real.cos ((n : ℝ) * p.1)) ^ 2) / 12 = ((1 - Real.cos (((2 * n : ℤ) : ℝ) * p.1)) / 24)
        * 1 := by
    push_cast
    rw [mul_assoc, Real.cos_two_mul]
    ring
  simp_rw [identity]
  rw [c19FrequencySquare, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun x : ℝ => (1 - Real.cos (((2 * n : ℤ) : ℝ) * x)) / 24)
      (fun _ : ℝ => (1 : ℝ))]
  have cint : (∫ _ in c19FrequencyInterval, (1 : ℝ)) = 2 * Real.pi := by
    have span : 0 ≤ Real.pi - (-Real.pi) := by linarith [Real.pi_pos]
    rw [c19FrequencyInterval, setIntegral_const, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal span,
      smul_eq_mul, mul_one]
    ring
  have integrableOne : IntegrableOn (fun _ : ℝ => (1 : ℝ)) c19FrequencyInterval :=
    continuous_const.integrableOn_Icc
  have integrableCos : IntegrableOn (fun x : ℝ => Real.cos (((2 * n : ℤ) : ℝ) * x))
    c19FrequencyInterval :=
    (by fun_prop : Continuous (fun x : ℝ => Real.cos (((2 * n : ℤ) : ℝ) * x))).integrableOn_Icc
  rw [integral_div, integral_sub integrableOne integrableCos, cint,
    frequency_cos_zero (2 * n) (mul_ne_zero (by decide) hn)]
  ring

private theorem kernel_gap_of_tangential_coordinate (i : CubicSite) (hi : i 0 ≠ 0) :
    (1 : ℝ) / 24 ≤ c19SliceKernel 0 - c19SliceKernel i := by
  let μ := volume.restrict c19FrequencySquare
  let low : ℝ × ℝ → ℝ := fun p => (1 - (Real.cos ((i 0 : ℝ) * p.1)) ^ 2) / 12
  have measurable : MeasurableSet c19FrequencySquare := measurableSet_Icc.prod measurableSet_Icc
  have hiLow : Integrable low μ :=
    (by dsimp [low]; fun_prop : Continuous low).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have comparison : low ≤ᵐ[μ] fun p => c19ShiftedSliceWave 0 p 0 - c19ShiftedSliceWave 0 p i := by
    filter_upwards [ae_restrict_mem measurable,
      (ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ × ℝ)) :
        ∀ᵐ p : ℝ × ℝ ∂μ, p ≠ 0)] with p hp hz
    let a := c19SliceDiagonal p.1 p.2
    let b := c19SliceAdjacent p.1 p.2
    let d := latticeSliceDiscriminant a b
    let rot := latticeSliceRoot a b
    let x := Real.cos ((i 0 : ℝ) * p.1)
    let y := Real.cos ((i 1 : ℝ) * p.2)
    have nonzero : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
      by_contra! both
      exact hz (Prod.ext both.1 both.2)
    have gap : |b| < a := c19_slice_gap p.1 p.2 (abs_le.mpr hp.1) (abs_le.mpr hp.2) nonzero
    have ha : 0 < a := (abs_nonneg b).trans_lt gap
    have pos : 0 < d := lattice_slice_discriminant_pos gap
    have da : d ≤ a :=
      (Real.sqrt_le_sqrt (sub_le_self (a ^ 2) (sq_nonneg b))).trans_eq (Real.sqrt_sq ha.le)
    have six : a ≤ 6 := by
      have h := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one p.2) (abs_nonneg (Real.cos p.1))
      rw [← abs_mul, mul_one] at h
      have h' := (neg_le_neg (h.trans (Real.abs_cos_le_one p.1))).trans (neg_abs_le _)
      dsimp [a, c19SliceDiagonal]
      linarith [Real.neg_one_le_cos p.1, Real.neg_one_le_cos p.2]
    have hx : |x| ≤ 1 := Real.abs_cos_le_one _
    have hy : |y| ≤ 1 := Real.abs_cos_le_one _
    have hrot : |rot| ≤ 1 := (lattice_slice_root_abs_lt_one gap).le
    have tail : |y * rot ^ (i 2).natAbs| ≤ 1 := by
      rw [abs_mul, abs_pow]
      exact (mul_le_mul_of_nonneg_right hy (pow_nonneg (abs_nonneg _) _)).trans
        (by rw [one_mul]; exact pow_le_one₀ (abs_nonneg _) hrot)
    have prod : x * y * rot ^ (i 2).natAbs ≤ |x| := by
      rw [mul_assoc]
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left tail (abs_nonneg x))
    have cosine : (1 - x ^ 2) / 2 ≤ 1 - x * y * rot ^ (i 2).natAbs := by
      nlinarith only [prod, sq_nonneg (1-|x|), sq_abs x]
    have cosinePos : 0 ≤ 1 - x ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (add_nonneg zero_le_one (abs_nonneg x)),
        sq_abs x]
    have D : (1 - x ^ 2) / 12 ≤ (1 - x * y * rot ^ (i 2).natAbs) / d := by
      apply (le_div_iff₀ pos).2
      nlinarith only [cosine, mul_nonneg cosinePos (sub_nonneg.mpr (da.trans six))]
    change low p ≤ _
    unfold c19ShiftedSliceWave c19ShiftedFrequencySlice latticeSliceGreen
    simp only [add_zero, Pi.zero_apply, Int.cast_zero, zero_mul, Real.cos_zero,
      Int.natAbs_zero, pow_zero, mul_one, one_mul]
    change (1 - x ^ 2) / 12 ≤ 1 / d - x * y * (rot ^ (i 2).natAbs / d)
    rw [show 1 / d - x * y * (rot ^ (i 2).natAbs / d) = (1 - x * y * rot ^ (i 2).natAbs) / d by
      ring]
    exact D
  have upper := (c19_shifted_slice_wave_integrable 0 le_rfl 0).sub
    (c19_shifted_slice_wave_integrable 0 le_rfl i)
  have h := integral_mono_ae hiLow upper comparison
  change (∫ p in c19FrequencySquare, (1 - (Real.cos ((i 0 : ℝ) * p.1)) ^ 2) / 12) ≤
    ∫ p in c19FrequencySquare, c19ShiftedSliceWave 0 p 0 - c19ShiftedSliceWave 0 p i at h
  rw [mean_cos_defect _ hi, integral_sub (c19_shifted_slice_wave_integrable 0 le_rfl 0)
    (c19_shifted_slice_wave_integrable 0 le_rfl i)] at h
  unfold c19SliceKernel c19ShiftedSliceKernel
  rw [← sub_div]
  apply (le_div_iff₀ (sq_pos_of_pos (by positivity : 0 < 2 * Real.pi))).2
  linarith only [h]

/-- The actual inverse-distance stencil gives a uniform difference
between the origin and every nonzero site. -/
theorem quiet_kernel_core_gap (i : CubicSite) (hi : i ≠ 0) :
    (1 : ℝ) / 24 ≤ c19SliceKernel 0 - c19SliceKernel i := by
  by_cases h0 : i 0 = 0
  · by_cases h2 : i 2 = 0
    · have h1 : i 1 ≠ 0 := by
        intro eq
        apply hi
        funext j
        fin_cases j <;> assumption
      let j := c19SwapSite 0 (c19SwapSite 1 i)
      have hj : j 0 ≠ 0 := by simpa [j, c19SwapSite, c19AxisSwap] using h1
      have gap := kernel_gap_of_tangential_coordinate j hj
      simpa only [j, c19_slice_kernel_swap] using gap
    · let j := c19SwapSite 0 i
      have hj : j 0 ≠ 0 := by simpa [j, c19SwapSite, c19AxisSwap] using h2
      have gap := kernel_gap_of_tangential_coordinate j hj
      simpa only [j, c19_slice_kernel_swap] using gap
  · exact kernel_gap_of_tangential_coordinate i h0

/-- Subtracting the squared frequency of the native core leaves a
positive matter stiffness away from that core. This is the gap in
the source frame, not a mass term added to the action. -/
theorem quiet_core_matter_gap :
    ∃ ε > 0, ∀ s ∈ Icc (0 : ℝ) ε, ∀ i : CubicSite, i ≠ 0 →
      s / 2 ≤ matterRate s i - matterRate s 0 := by
  obtain ⟨η, hη, admissible⟩ := quiet_admissible
  obtain ⟨M, hM, hG⟩ := c19_slice_kernel_inverse_distance_bound
  let C := 3 * (38 * M) ^ 5 / 19 ^ 8
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let ε := min η (1 / (3 * (C + 1)))
  refine ⟨ε, lt_min hη (by positivity), fun s hs i hi => ?_⟩
  have sη : s ∈ Icc (0 : ℝ) η := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  have sC := (le_div_iff₀ (show 0 < 3 * (C + 1) by positivity)).mp
    (hs.2.trans (min_le_right η _))
  have s1 : s ≤ 1 := by nlinarith only [sC, mul_nonneg hs.1 hC]
  have r₀ := (admissible s sη 0).1
  have rᵢ := (admissible s sη i).1
  have dr : s / 24 ≤ dentRadius s i - dentRadius s 0 := by
    have h := mul_le_mul_of_nonneg_left (quiet_kernel_core_gap i hi) hs.1
    unfold dentRadius
    nlinarith only [h]
  have rdent : 361 - dentRadius s 0 ^ 2 = s * c19SliceKernel 0 * (19 + dentRadius s 0) := by
    unfold dentRadius
    ring
  have rpos : 0 ≤ 361 - dentRadius s 0 ^ 2 := by
    rw [rdent]
    positivity [hs.1, green_nonnegative 0, r₀.1]
  have greenBound : c19SliceKernel 0 ≤ M := by
    have hab := hG 0
    have casts : (fun a : Fin 3 => ((0 : CubicSite) a : ℝ)) = 0 := by funext a; simp
    have hzero : latticeRadius 0 = 0 := by unfold latticeRadius; rw [casts]; simp
    simpa [hzero, abs_of_nonneg (green_nonnegative 0)] using hab
  have rupper : 361 - dentRadius s 0 ^ 2 ≤ s * (38 * M) := by
    rw [rdent, mul_assoc, mul_comm 38]
    refine mul_le_mul_of_nonneg_left ?_ hs.1
    exact mul_le_mul greenBound (by linarith [r₀.2]) (by linarith [r₀.1]) hM
  have well : -w (dentRadius s 0 ^ 2) ≤ C * s ^ 5 := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rpos rupper 5)
      (show (0 : ℝ) ≤ 3 / 19 ^ 8 by norm_num)
    unfold w C
    nlinarith only [h]
  have wells : C * s ^ 5 ≤ s / 3 := by
    have s₄ : s ^ 4 ≤ s := by
      have h := mul_le_mul_of_nonneg_left (pow_le_one₀ hs.1 s1 (n := 3)) hs.1
      nlinarith only [h]
    have sub := mul_le_mul_of_nonneg_left s₄ hC
    have small : C * s ^ 4 ≤ 1 / 3 := by nlinarith only [sub, sC, hs.1]
    nlinarith only [mul_le_mul_of_nonneg_right small hs.1]
  have core : 12 * s / dentRadius s 0 ≤ (2 / 3) * s := by
    apply (div_le_iff₀ (show 0 < dentRadius s 0 by linarith [r₀.1])).2
    nlinarith only [mul_le_mul_of_nonneg_left r₀.1 hs.1]
  have populationCore : pointPopulation s 0 ≤ s := by
    rw [pointPopulation, ite_eq_left (rfl : (0 : CubicSite) = 0), mul_one]
    linarith only [well, wells, core]
  have sqgap : 3 * s / 2 ≤ dentRadius s i ^ 2 - dentRadius s 0 ^ 2 := by
    have sum := mul_le_mul_of_nonneg_left
      (show 36 ≤ dentRadius s i + dentRadius s 0 by linarith [rᵢ.1, r₀.1])
      (show 0 ≤ s / 24 by positivity [hs.1])
    have difference := mul_le_mul_of_nonneg_right dr
      (show 0 ≤ dentRadius s i + dentRadius s 0 by linarith [rᵢ.1, r₀.1])
    nlinarith only [sum, difference]
  unfold matterRate
  linarith only [sqgap, populationCore, (admissible s sη i).2.1.1]

end
end Rydberg.Quiet
