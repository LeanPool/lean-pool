/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanQuantumSpeedLimitDerivation. -/
module

public import LeanPool.C19QuantumSpeedLimit.NativeOrbit

/-! # Saturation for the action's free matter tangent -/

@[expose] public section

namespace C19SpeedLimit

open C19Core.CoarseGraining LeanDirac LeanGauge Complex

noncomputable section

/-- The squared phase rates of the uniform and axis-wave modes in the free orbit. -/
def freeRates : Fin 2 → ℝ := twoRates 361 385

/-- Matter readout of the free tangent. The two polarizations use the same
C19 axis character as the finite-amplitude solution. -/
def freeLayer (h : ℝ) (n : ℕ) : State Cell :=
  stateOfLayer (calibrationLayer (axisWave 4)
    (modeAt h freeRates twoAmplitudes n 0) (modeAt h freeRates twoAmplitudes n 1) 0)

/-- Full native data used for differentiating the centered map at zero matter
amplitude and at the homogeneous χ equilibrium. -/
def freeLine (h : ℝ) (n : ℕ) (e : ℝ) : State Cell :=
  stateOfLayer (calibrationLayer (axisWave 4)
    ((e : ℂ) * modeAt h freeRates twoAmplitudes n 0)
    ((e : ℂ) * modeAt h freeRates twoAmplitudes n 1) 19)

theorem free_overlap (h : ℝ) (n : ℕ) (x : Cell) :
    matterOverlap (freeLayer h 0) (freeLayer h n) x =
      tickOverlap h freeRates twoAmplitudes n := by
  simp [freeLayer, overlap_layer, tickOverlap, Fin.sum_univ_two, modeAt]

private theorem freeK_nonneg (j : Fin 2) : 0 ≤ freeRates j := by
  fin_cases j <;> norm_num [freeRates, twoRates]

private theorem freeK_cap (j : Fin 2) : freeRates j ≤ 386 := by
  fin_cases j <;> norm_num [freeRates, twoRates]

private theorem normSq_19 : normSq (19 : ℂ) = 361 := by norm_num

private theorem scaled_mode_weight (h : ℝ) (n : ℕ) (e : ℝ) (j : Fin 2)
    (hh : 0 ≤ h) (hmax : h ≤ 1 / 18) :
    normSq ((e : ℂ) * modeAt h freeRates twoAmplitudes n j) = e ^ 2 / 2 := by
  rw [normSq_mul, mode_weight_conserved _ _ _ _ _ (freeK_nonneg j)
    (small_step_stable hh hmax (freeK_nonneg j) (freeK_cap j)).le, twoAmplitudes_weight]
  simp [equalWeight, normSq_ofReal, sq, div_eq_mul_inv]

/-- The actual native update has the free next layer as its linear term,
with its exact cubic remainder in both transverse matter components. -/
theorem free_native_matter_expansion {h : ℝ} (hh : 0 ≤ h) (hmax : h ≤ 1 / 18)
    (n : ℕ) (e : ℝ) (x : Cell) (j : Fin 3) :
    (LeanGauge.advance h (c19Bond (periodicC19Geometry 4))
      (freeLine h n e) (freeLine h (n + 1) e)).psi x j =
      (e : ℂ) * (freeLayer h (n + 2)).psi x j -
        (h : ℂ)^2 * (e : ℂ)^3 * (freeLayer h (n + 1)).psi x j := by
  have hstep := native_vector_step (periodicC19Geometry 4) h
    (freeLine h n e) (freeLine h (n + 1) e)
  simp only [freeLine, vectorLayer_stateOfLayer,
    calibration_vector_force _ _ waveRate (axisWave_norm 4) wave_stencil,
    scaled_mode_weight _ _ _ _ hh hmax, normSq_19, two_nsmul] at hstep
  have hcoord := congrArg (fun v : VectorLayer Cell => (v x).1 j) hstep
  change (LeanGauge.advance h (c19Bond (periodicC19Geometry 4))
    (freeLine h n e) (freeLine h (n + 1) e)).psi x j = _ at hcoord
  have hrec (k : Fin 2) := mode_recurrence h freeRates twoAmplitudes n k (freeK_nonneg k)
    (small_step_stable hh hmax (freeK_nonneg k) (freeK_cap k)).le
  -- The recurrence is applied independently in each active component.
  fin_cases j
  · simpa [vectorLayer, atSite, freeLayer, stateOfLayer, calibrationLayer] using hcoord
  · simp only [Fin.mk_one, Fin.isValue, clockRate, add_halves, neg_add_rev, real_smul, ofReal_add,
      ofReal_neg, ofReal_ofNat, ofReal_pow, neg_smul, Pi.add_apply, Pi.sub_apply,
      calibrationLayer, Prod.mk_add_mk, Matrix.add_cons, Matrix.head_cons, add_zero,
      Matrix.tail_cons, Matrix.empty_add_empty, Prod.mk_sub_mk, Matrix.sub_cons, sub_self,
      Matrix.zero_empty, add_sub_cancel_right, Pi.smul_apply, neg_mul, Prod.smul_mk,
      Matrix.smul_cons, smul_zero, smul_neg, Matrix.smul_empty, zero_add, Matrix.cons_val_one,
      Matrix.cons_val_zero] at hcoord
    change (LeanGauge.advance h (c19Bond (periodicC19Geometry 4))
      (freeLine h n e) (freeLine h (n + 1) e)).psi x 1 =
        (e : ℂ) * modeAt h freeRates twoAmplitudes (n + 2) 0 -
      (h : ℂ)^2 * (e : ℂ)^3 * modeAt h freeRates twoAmplitudes (n + 1) 0
    rw [hcoord, hrec 0]
    change _ = (e : ℂ) * (((2 - h ^ 2 * 361 : ℝ) : ℂ) *
      modeAt h freeRates twoAmplitudes (n + 1) 0 - modeAt h freeRates twoAmplitudes n 0) - _
    push_cast
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, clockRate, add_halves, neg_add_rev, real_smul,
      ofReal_add, ofReal_neg, ofReal_ofNat, ofReal_pow, rulerRate, waveRate, ofReal_div,
      ofReal_mul, neg_smul, Pi.add_apply, Pi.sub_apply, calibrationLayer, Prod.mk_add_mk,
      Matrix.add_cons, Matrix.head_cons, add_zero, Matrix.tail_cons, Matrix.empty_add_empty,
      Prod.mk_sub_mk, Matrix.sub_cons, sub_self, Matrix.zero_empty, add_sub_cancel_right,
      Pi.smul_apply, Prod.smul_mk, Matrix.smul_cons, smul_zero, Matrix.smul_empty, smul_neg,
      zero_add, Matrix.cons_val] at hcoord
    change (LeanGauge.advance h (c19Bond (periodicC19Geometry 4))
      (freeLine h n e) (freeLine h (n + 1) e)).psi x 2 =
        (e : ℂ) * (modeAt h freeRates twoAmplitudes (n + 2) 1 * axisWave 4 x) -
      (h : ℂ)^2 * (e : ℂ)^3 * (modeAt h freeRates twoAmplitudes (n + 1) 1 * axisWave 4 x)
    rw [hcoord, hrec 1]
    change _ = (e : ℂ) * ((((2 - h ^ 2 * 385 : ℝ) : ℂ) *
      modeAt h freeRates twoAmplitudes (n + 1) 1 - modeAt h freeRates twoAmplitudes n 1) *
        axisWave 4 x) - _
    push_cast
    ring

/-- A kernel-checked derivative of the unmodified coupled step. -/
theorem free_native_matter_derivative {h : ℝ} (hh : 0 ≤ h) (hmax : h ≤ 1 / 18)
    (n : ℕ) (x : Cell) (j : Fin 3) :
    HasDerivAt (fun e : ℝ => (LeanGauge.advance h (c19Bond (periodicC19Geometry 4))
      (freeLine h n e) (freeLine h (n + 1) e)).psi x j)
      ((freeLayer h (n + 2)).psi x j) 0 := by
  simp_rw [free_native_matter_expansion hh hmax]
  have hx := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
    ((freeLayer h (n + 2)).psi x j)
  have hc := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).pow 3).mul_const
    ((h : ℂ)^2 * (freeLayer h (n + 1)).psi x j)
  convert hx.fun_sub hc using 1
  · funext e
    simp
    ring
  · simp

/-- At the matter tangent order the regulator's backreaction vanishes even
though the native regulator update participates in the differentiated map. -/
theorem free_native_chi_derivative {h : ℝ} (hh : 0 ≤ h) (hmax : h ≤ 1 / 18)
    (n : ℕ) (x : Cell) (j : Fin 3) :
    HasDerivAt (fun e : ℝ => (LeanGauge.advance h (c19Bond (periodicC19Geometry 4))
      (freeLine h n e) (freeLine h (n + 1) e)).chi x j) 0 0 := by
  have hstep (e : ℝ) := native_vector_step (periodicC19Geometry 4) h
    (freeLine h n e) (freeLine h (n + 1) e)
  simp only [freeLine, vectorLayer_stateOfLayer,
    calibration_vector_force _ _ waveRate (axisWave_norm 4) wave_stencil,
    scaled_mode_weight _ _ _ _ hh hmax, normSq_19, two_nsmul] at hstep
  have hcoord (e : ℝ) := by
    have hc := congrArg (fun v : VectorLayer Cell => (v x).2 j) (hstep e)
    change (LeanGauge.advance h (c19Bond (periodicC19Geometry 4))
      (freeLine h n e) (freeLine h (n + 1) e)).chi x j = _ at hc
    exact hc
  fin_cases j
  · have he (e : ℝ) : (LeanGauge.advance h (c19Bond (periodicC19Geometry 4))
        (freeLine h n e) (freeLine h (n + 1) e)).chi x 0 =
          19 + (e : ℂ)^2 * (-(h : ℂ)^2 * (373 / 361) * 19) := by
      have hc := hcoord e
      change (LeanGauge.advance h (c19Bond (periodicC19Geometry 4))
        (freeLine h n e) (freeLine h (n + 1) e)).chi x 0 = _ at hc
      rw [hc]
      simp [calibrationLayer, calibrationChiRate,
        calibrationWell, waveRate, Complex.real_smul]
      ring
    change HasDerivAt (fun e : ℝ => (LeanGauge.advance h (c19Bond (periodicC19Geometry 4))
      (freeLine h n e) (freeLine h (n + 1) e)).chi x 0) 0 0
    rw [show _ = _ from funext he]
    have he2 := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).pow 2).mul_const
      (-(h : ℂ)^2 * (373 / 361) * 19)
    simpa using he2.const_add (19 : ℂ)
  · have he (e : ℝ) : (LeanGauge.advance h (c19Bond (periodicC19Geometry 4))
        (freeLine h n e) (freeLine h (n + 1) e)).chi x 1 = 0 := by
      simpa [vectorLayer, atSite, calibrationLayer] using hcoord e
    change HasDerivAt (fun e : ℝ => (LeanGauge.advance h (c19Bond (periodicC19Geometry 4))
      (freeLine h n e) (freeLine h (n + 1) e)).chi x 1) 0 0
    rw [show _ = _ from funext he]
    exact hasDerivAt_const _ _
  · have he (e : ℝ) : (LeanGauge.advance h (c19Bond (periodicC19Geometry 4))
        (freeLine h n e) (freeLine h (n + 1) e)).chi x 2 = 0 := by
      simpa [vectorLayer, atSite, calibrationLayer] using hcoord e
    change HasDerivAt (fun e : ℝ => (LeanGauge.advance h (c19Bond (periodicC19Geometry 4))
      (freeLine h n e) (freeLine h (n + 1) e)).chi x 2) 0 0
    rw [show _ = _ from funext he]
    exact hasDerivAt_const _ _

/-- Two positively phased free modes reach exact zero overlap for the first
time on tick 128 at a common admissible native timestep. -/
theorem free_first_saturating_tick :
    ∃ h ∈ Set.Ioo (0 : ℝ) (1 / 18),
      (∀ n x j, HasDerivAt (fun e : ℝ => (LeanGauge.advance h (c19Bond (periodicC19Geometry 4))
        (freeLine h n e) (freeLine h (n + 1) e)).psi x j)
        ((freeLayer h (n + 2)).psi x j) 0) ∧
      (∀ n x j, HasDerivAt (fun e : ℝ => (LeanGauge.advance h (c19Bond (periodicC19Geometry 4))
        (freeLine h n e) (freeLine h (n + 1) e)).chi x j) 0 0) ∧
      (∀ x, matterOverlap (freeLayer h 0) (freeLayer h 128) x = 0) ∧
      (128 : ℝ) * h * Real.sqrt
        (variance equalWeight (twoRates (frequency h 361) (frequency h 385))) = Real.pi / 2 ∧
      ∀ m : ℕ, m < 128 → ∀ x, matterOverlap (freeLayer h 0) (freeLayer h m) x ≠ 0 := by
  obtain ⟨h, hh, hg⟩ := exists_step_for_gap (A := 361) (B := 385) (H := 1/18)
    (gap := Real.pi / 128) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by positivity) (by linarith [Real.pi_le_four])
  have hhalf : (128 : ℝ) * (tickAngle h 385 - tickAngle h 361) = Real.pi := by rw [hg]; ring
  have hcap := small_step_stable hh.1.le hh.2.le (K := 385) (by norm_num) (by norm_num)
  obtain ⟨hz, hmt, hearly⟩ := twoMode_tick_saturation hh.1
    (by norm_num : (0 : ℝ) ≤ 361) (by norm_num : (361 : ℝ) ≤ 385) hcap.le hhalf
  have hf : (fun j => frequency h (twoRates 361 385 j)) =
      twoRates (frequency h 361) (frequency h 385) := by
    funext j
    fin_cases j <;> rfl
  rw [hf] at hmt
  exact ⟨h, hh, free_native_matter_derivative hh.1.le hh.2.le,
    free_native_chi_derivative hh.1.le hh.2.le,
    fun x => (free_overlap h 128 x).trans hz, hmt,
    fun m hm x hx => hearly m hm ((free_overlap h m x).symm.trans hx)⟩

end

end C19SpeedLimit
