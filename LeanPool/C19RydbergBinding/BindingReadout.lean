/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19RydbergBinding.NativeProbe
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # Centered carrier phase and normalized overlaps -/

@[expose] public section

namespace Rydberg.BindingReadout

open Stage1Native Filter
open scoped Topology ComplexConjugate BigOperators
noncomputable section

/-- Positive native phase angle of a centered harmonic step with stiffness q. -/
def angle (q : ℝ) : ℝ := Real.arccos (1 - q / 722)

/-- The positive phase is read from the centered update at its native
time step. A continuous-time oscillator is not used for the readout. -/
theorem native_phase_angle (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1444) :
    (V2.harmonicPhaseStep (1 / 19) q).re = Real.cos (angle q) ∧
      (V2.harmonicPhaseStep (1 / 19) q).im = Real.sin (angle q) := by
  have h₀ : -1 ≤ 1 - q / 722 := by linarith [hq.2]
  have h₁ : 1 - q / 722 ≤ 1 := by linarith [hq.1]
  constructor
  · rw [angle, Real.cos_arccos h₀ h₁]
    simp [V2.harmonicPhaseStep]
    ring
  · rw [angle, Real.sin_arccos]
    change (1 / 19 : ℝ) * Real.sqrt (V2.centeredPhaseRateSq (1 / 19) q) = _
    rw [show 1 - (1 - q / 722) ^ 2 = (1 / 19 : ℝ) ^ 2 * V2.centeredPhaseRateSq (1 / 19) q by
      unfold V2.centeredPhaseRateSq; ring]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

theorem angle_derivative_at_threshold :
    HasDerivAt angle (1 / (361 * Real.sqrt 3)) 361 := by
  have inner : HasDerivAt (fun q : ℝ => 1 - q / 722) (-(1 / 722)) 361 := by
    simpa only [id_eq] using ((hasDerivAt_id (361 : ℝ)).div_const 722).const_sub 1
  have outer := Real.hasDerivAt_arccos (x := 1 - (361 : ℝ) / 722) (by norm_num) (by norm_num)
  have hcomp := outer.comp (361 : ℝ) inner
  have coefficient : (-(1 / Real.sqrt (1 - (1 - (361 : ℝ) / 722) ^ 2))) * (-(1 / 722)) =
      1 / (361 * Real.sqrt 3) := by
    have h : 1 - (1 - (361 : ℝ) / 722) ^ 2 = (1 / 4 : ℝ) * 3 := by norm_num
    rw [h, Real.sqrt_mul (by norm_num)]
    have root : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [root]
    ring
  rw [coefficient] at hcomp
  exact hcomp

/-- Every convergent native squared-frequency defect on the binding
scale has a centered phase-frequency limit on the same scale. -/
theorem angle_limit_on_binding_scale (s q : ℕ → ℝ) (b : ℝ)
    (mesh : Tendsto s atTop (𝓝 0)) (positive : ∀ n, 0 < s n)
    (bound : ∀ᶠ n in atTop, q n < 361)
    (spectral : Tendsto (fun n => (361 - q n) / (s n) ^ 2) atTop (𝓝 b)) :
    Tendsto (fun n => (angle 361 - angle (q n)) / (s n) ^ 2) atTop
      (𝓝 ((1 / (361 * Real.sqrt 3)) * b)) := by
  have scaled : Tendsto (fun n => 361 - q n) atTop (𝓝 0) := by
    have h := spectral.mul (mesh.pow 2)
    rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    exact h.congr (fun n => div_mul_cancel₀ (361 - q n) (pow_ne_zero _ (positive n).ne'))
  have converges : Tendsto q atTop (𝓝 361) := by
    have h := scaled.const_sub (361 : ℝ)
    simpa using h
  have within : Tendsto q atTop (𝓝[≠] 361) := by
    refine tendsto_nhdsWithin_iff.2 ⟨converges, ?_⟩
    filter_upwards [bound] with n hn
    exact ne_of_lt hn
  have transfer := (angle_derivative_at_threshold.tendsto_slope.comp within).mul spectral
  apply transfer.congr'
  filter_upwards [bound] with n hn
  change slope angle 361 (q n) * ((361 - q n) / (s n) ^ 2) =
    (angle 361 - angle (q n)) / (s n) ^ 2
  rw [slope_def_field]
  have hq : q n - 361 ≠ 0 := sub_ne_zero.mpr hn.ne
  field_simp [hq, (positive n).ne']
  ring

/-- After comparison with a trial carrier, convergence of the live
complex overlap to one removes its phase correction on a fixed
positive binding-time window. -/
theorem live_phase_correction_limit (comparison : ℕ → ℂ) (slowElapsed : ℕ → ℝ)
    (T : ℝ) (hT : 0 < T)
    (readout : Tendsto comparison atTop (𝓝 1))
    (elapsed : Tendsto slowElapsed atTop (𝓝 T)) :
    Tendsto (fun n => Complex.arg (comparison n) / slowElapsed n) atTop (𝓝 0) := by
  have hmem : (1 : ℂ) ∈ Complex.slitPlane := by simp [Complex.slitPlane]
  have phase := (Complex.continuousAt_arg hmem).tendsto.comp readout
  have result := phase.div elapsed hT.ne'
  change Tendsto (fun n => (comparison n).arg / slowElapsed n) atTop
    (𝓝 ((1 : ℂ).arg / T)) at result
  simpa only [Complex.arg_one, zero_div] using result

/-- The phase reading of a live packet has the same limit as its
calculated carrier once the overlap and elapsed-time tests pass. -/
theorem live_binding_limit (s q : ℕ → ℝ) (comparison : ℕ → ℂ) (slowElapsed : ℕ → ℝ)
    (b T : ℝ) (hT : 0 < T)
    (mesh : Tendsto s atTop (𝓝 0)) (positive : ∀ n, 0 < s n)
    (bound : ∀ᶠ n in atTop, q n < 361)
    (spectral : Tendsto (fun n => (361 - q n) / (s n) ^ 2) atTop (𝓝 b))
    (readout : Tendsto comparison atTop (𝓝 1))
    (elapsed : Tendsto slowElapsed atTop (𝓝 T)) :
    Tendsto (fun n => (angle 361 - angle (q n)) / (s n) ^ 2 -
      Complex.arg (comparison n) / slowElapsed n) atTop
      (𝓝 ((1 / (361 * Real.sqrt 3)) * b)) := by
  simpa using (angle_limit_on_binding_scale s q b mesh positive bound spectral).sub
    (live_phase_correction_limit comparison slowElapsed T hT readout elapsed)

/-- Residual of the scalar carrier recurrence for the measured complex overlap. -/
def projectedDefect (z : ℂ) (overlap : ℕ → ℂ) (n : ℕ) : ℂ :=
  overlap (n + 2) - (z + conj z) * overlap (n + 1) + overlap n

/-- Positive-phase overlap channel formed from two adjacent layers. -/
def demodulatedChannel (z : ℂ) (overlap : ℕ → ℂ) (n : ℕ) : ℂ :=
  (conj z) ^ n * (overlap (n + 1) - conj z * overlap n)

/-- The positive phase channel compares adjacent samples. The
counter-rotating solution cancels exactly in this readout. -/
theorem demodulated_channel_increment (z : ℂ) (hz : Complex.normSq z = 1) (overlap : ℕ → ℂ)
    (n : ℕ) :
    demodulatedChannel z overlap (n + 1) - demodulatedChannel z overlap n =
      (conj z) ^ (n + 1) * projectedDefect z overlap n := by
  have prod : z * conj z = 1 := by rw [Complex.mul_conj, hz, Complex.ofReal_one]
  unfold demodulatedChannel projectedDefect
  simp only [pow_succ]
  linear_combination ((conj z) ^ n * overlap (n + 1)) * prod

theorem projected_channel_sum_bound (z : ℂ) (hz : Complex.normSq z = 1) (overlap : ℕ → ℂ)
    (B : ℝ) (N : ℕ) (defect : ∀ j < N, ‖projectedDefect z overlap j‖ ≤ B) :
    ‖demodulatedChannel z overlap N - demodulatedChannel z overlap 0‖ ≤ (N : ℝ) * B := by
  have hn : ‖z‖ = 1 := by
    rw [Complex.normSq_eq_norm_sq] at hz
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hz)
  have each (j : ℕ) (hj : j < N) :
      ‖demodulatedChannel z overlap (j + 1) - demodulatedChannel z overlap j‖ ≤ B := by
    rw [demodulated_channel_increment z hz, norm_mul, norm_pow, Complex.norm_conj, hn, one_pow,
      one_mul]
    exact defect j hj
  have sumBound : ∀ j ≤ N, ‖demodulatedChannel z overlap j - demodulatedChannel z overlap 0‖ ≤
      (j : ℝ) * B := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j < N := Nat.lt_of_succ_le hj
      have split :
          demodulatedChannel z overlap (j + 1) - demodulatedChannel z overlap 0 =
          (demodulatedChannel z overlap (j + 1) - demodulatedChannel z overlap j)+
          (demodulatedChannel z overlap j - demodulatedChannel z overlap 0) := by ring
      rw [split]
      refine (norm_add_le _ _).trans ?_
      have h := add_le_add (each j hj') (ih hj'.le)
      push_cast
      linarith only [h]
  exact sumBound N le_rfl

/-- A tested overlap can converge on the slow window even when the
energy estimate is too weak to control the unweighted packet error. -/
theorem projected_channel_binding_bound (z : ℂ) (hz : Complex.normSq z = 1) (overlap : ℕ → ℂ)
    (s D T : ℝ) (hD : 0 ≤ D) (N : ℕ) (window : (N : ℝ) * s ^ 2 ≤ T)
    (defect : ∀ j < N, ‖projectedDefect z overlap j‖ ≤ D * s ^ 2 * Real.sqrt s) :
    ‖demodulatedChannel z overlap N - demodulatedChannel z overlap 0‖ ≤ D * T * Real.sqrt s := by
  refine (projected_channel_sum_bound z hz overlap _ N defect).trans ?_
  have horizon := mul_le_mul_of_nonneg_right window
    (mul_nonneg hD (Real.sqrt_nonneg s))
  nlinarith only [horizon]

/-- A uniform little-o defect on the binding scale is sufficient.
The spatial consistency proof need not supply a power-law rate. -/
theorem projected_channel_overlap_vanishing (s error : ℕ → ℝ) (returns : ℕ → ℕ → ℂ)
    (z : ℕ → ℂ) (N : ℕ → ℕ) (W c : ℝ)
    (vanish : Tendsto error atTop (𝓝 0))
    (herror : ∀ n, 0 ≤ error n) (hW : 0 ≤ W) (hc : 0 < c)
    (unit : ∀ n, Complex.normSq (z n) = 1)
    (initial : ∀ n, c ≤ ‖demodulatedChannel (z n) (returns n) 0‖)
    (window : ∀ n, (N n : ℝ) * (s n) ^ 2 ≤ W)
    (defect : ∀ n j, j < N n → ‖projectedDefect (z n) (returns n) j‖ ≤
      (s n) ^ 2 * error n) :
    Tendsto (fun n => demodulatedChannel (z n) (returns n) (N n) /
      demodulatedChannel (z n) (returns n) 0) atTop (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have upper : Tendsto (fun n => W * error n / c) atTop (𝓝 0) := by
    simpa using (vanish.const_mul W).div_const c
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) upper
  let a := demodulatedChannel (z n) (returns n) (N n)
  let b := demodulatedChannel (z n) (returns n) 0
  have hb : 0 < ‖b‖ := hc.trans_le (initial n)
  have nz : b ≠ 0 := norm_pos_iff.1 hb
  change ‖a / b - 1‖ ≤ W * error n / c
  rw [show a / b - 1 = (a - b) / b by field_simp [nz], norm_div]
  have diff : ‖a - b‖ ≤ W * error n := by
    refine (projected_channel_sum_bound _ (unit n) _ _ (N n) (defect n)).trans ?_
    have scale := mul_le_mul_of_nonneg_right (window n) (herror n)
    nlinarith only [scale]
  exact (div_le_div_of_nonneg_right diff hb.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg hW (herror n)) hc (initial n))

theorem projected_channel_overlap_eventually (s error : ℕ → ℝ) (returns : ℕ → ℕ → ℂ)
    (z : ℕ → ℂ) (N : ℕ → ℕ) (W c : ℝ)
    (vanish : Tendsto error atTop (𝓝 0)) (hW : 0 ≤ W) (hc : 0 < c)
    (ready : ∀ᶠ n in atTop, 0 ≤ error n ∧ Complex.normSq (z n) = 1 ∧
      c ≤ ‖demodulatedChannel (z n) (returns n) 0‖ ∧ (N n : ℝ) * (s n) ^ 2 ≤ W ∧
        ∀ j < N n, ‖projectedDefect (z n) (returns n) j‖ ≤ (s n) ^ 2 * error n) :
    Tendsto (fun n => demodulatedChannel (z n) (returns n) (N n) /
      demodulatedChannel (z n) (returns n) 0) atTop (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have upper : Tendsto (fun n => W * error n / c) atTop (𝓝 0) := by
    simpa using (vanish.const_mul W).div_const c
  refine squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) ?_ upper
  filter_upwards [ready] with n ⟨herror, unit, initial, window, defect⟩
  let a := demodulatedChannel (z n) (returns n) (N n)
  let b := demodulatedChannel (z n) (returns n) 0
  have hb : 0 < ‖b‖ := hc.trans_le initial
  have nz : b ≠ 0 := norm_pos_iff.1 hb
  change ‖a / b - 1‖ ≤ W * error n / c
  rw [show a / b - 1 = (a - b) / b by field_simp [nz], norm_div]
  have diff : ‖a - b‖ ≤ W * error n := by
    refine (projected_channel_sum_bound _ unit _ _ (N n) defect).trans ?_
    have scale := mul_le_mul_of_nonneg_right window herror
    nlinarith only [scale]
  exact (div_le_div_of_nonneg_right diff hb.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg hW herror) hc initial)

theorem projected_channel_overlap_limit (s : ℕ → ℝ) (returns : ℕ → ℕ → ℂ)
    (z : ℕ → ℂ) (N : ℕ → ℕ) (D W c : ℝ)
    (mesh : Tendsto s atTop (𝓝 0))
    (hD : 0 ≤ D) (hW : 0 ≤ W) (hc : 0 < c)
    (unit : ∀ n, Complex.normSq (z n) = 1)
    (initial : ∀ n, c ≤ ‖demodulatedChannel (z n) (returns n) 0‖)
    (window : ∀ n, (N n : ℝ) * (s n) ^ 2 ≤ W)
    (defect : ∀ n j, j < N n → ‖projectedDefect (z n) (returns n) j‖ ≤
      D * (s n) ^ 2 * Real.sqrt (s n)) :
    Tendsto (fun n => demodulatedChannel (z n) (returns n) (N n) /
      demodulatedChannel (z n) (returns n) 0) atTop (𝓝 1) := by
  have hroot : Tendsto (fun n => Real.sqrt (s n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp mesh
  have herror : Tendsto (fun n => D * Real.sqrt (s n)) atTop (𝓝 0) := by
    simpa using hroot.const_mul D
  refine projected_channel_overlap_vanishing s (fun n => D * Real.sqrt (s n)) returns z N
    W c herror (fun n => mul_nonneg hD (Real.sqrt_nonneg _)) hW hc unit initial window ?_
  intro n j hj
  convert defect n j hj using 1
  ring

end
end Rydberg.BindingReadout
