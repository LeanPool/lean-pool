/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173BrownianIncrementMoments
public import LeanPool.C173.C173ForceDifference
public import LeanPool.C173.C173PhysicalStateMoments
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The exact physical increment of the C173 additive-noise model

The shifted-path premise used for the uniform state moments gives the integral
of the literal polynomial force. This proves the increment on any closed
subinterval of that premise and matches its noise term to the Brownian bounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace C173

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- The derivative convention in the shifted ODE is the negative printed force. -/
theorem pathwise_drift_eq_neg_quarticForce (K : ι → ι → ℝ) (g h x : ι → ℝ) :
    (fun i ↦ Pathwise.drift K g h x i) = -quarticForce K g h x := by
  funext i
  simp only [Pathwise.drift, quarticForce, Pi.neg_apply]
  ring

/-- Integrating the shifted coordinate equation along a closed interval gives the exact
unshifted increment. The literal force is time-integrable on each such path. -/
theorem shifted_path_increment_eq_noise_sub_force (K : ι → ι → ℝ) (g h : ι → ℝ)
    (y z : ℝ → ι → ℝ) {a b : ℝ} (hab : a ≤ b) (hz : ContinuousOn z (Icc a b))
    (hy : ∀ s ∈ Icc a b, ∀ i, HasDerivAt (fun t ↦ y t i)
      (Pathwise.drift K g h (y s + z s) i) s) :
    IntervalIntegrable (fun s ↦ quarticForce K g h (y s + z s)) volume a b ∧
      (y b + z b) - (y a + z a) =
        (z b - z a) - ∫ s in a..b, quarticForce K g h (y s + z s) := by
  have hyderiv (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt y (-quarticForce K g h (y s + z s)) s := by
    rw [← pathwise_drift_eq_neg_quarticForce, hasDerivAt_pi]
    exact hy s hs
  have hycont : ContinuousOn y (Icc a b) :=
    fun s hs ↦ (hyderiv s hs).continuousAt.continuousWithinAt
  have hfcont : Continuous (quarticForce K g h) := by
    apply continuous_pi
    intro i
    simpa only [quarticForce_eq_eval] using
      MvPolynomial.continuous_eval (ScalarExtractor.force K g h i)
  have hf : IntervalIntegrable (fun s ↦ quarticForce K g h (y s + z s)) volume a b :=
    (hfcont.comp_continuousOn (hycont.add hz)).intervalIntegrable_of_Icc hab
  have hyinc : y b - y a = -(∫ s in a..b, quarticForce K g h (y s + z s)) := by
    have hFTC : (∫ s in a..b, -quarticForce K g h (y s + z s)) = y b - y a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hyderiv s (by simpa only [uIcc_of_le hab] using hs)) hf.neg
    rw [intervalIntegral.integral_neg] at hFTC
    exact hFTC.symm
  refine ⟨hf, ?_⟩
  rw [add_sub_add_comm, hyinc]
  abel

omit [Fintype ι] [MeasurableSpace Ω] in
/-- The real-time additive noise normalization and the usual nonnegative-time
Brownian increment agree coordinate by coordinate. -/
theorem additiveNoise_increment_eq_scaled (W : ι → ℝ≥0 → Ω → ℝ) (T : ℝ) (w : Ω) (a b : ℝ) :
    additiveNoise W T w b - additiveNoise W T w a =
      Real.sqrt (2 * T) • (fun i ↦ W i b.toNNReal w - W i a.toNNReal w) := by
  funext i
  simp only [additiveNoise, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The a.s. shifted path hypothesis from the physical state-moment theorem yields the
literal integrated SDE with amplitude `√(2T)` on every ordered subinterval of its horizon. -/
theorem ae_physical_increment_eq_noise_sub_force {μ : Measure Ω}
    (W : ι → ℝ≥0 → Ω → ℝ) (T : ℝ) (K : ι → ι → ℝ) (g h : ι → ℝ)
    (y : Ω → ℝ → ι → ℝ) {H : ℝ}
    (hPath : ∀ᵐ w ∂μ, ContinuousOn (additiveNoise W T w) (Icc 0 H) ∧
      ∀ s ∈ Icc 0 H, ∀ i, HasDerivAt (fun v ↦ y w v i)
        (Pathwise.drift K g h (y w s + additiveNoise W T w s) i) s) :
    ∀ᵐ w ∂μ, ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ H →
      IntervalIntegrable (fun s ↦ quarticForce K g h (y w s + additiveNoise W T w s))
        volume a b ∧
      (y w b + additiveNoise W T w b) - (y w a + additiveNoise W T w a) =
        Real.sqrt (2 * T) • (fun i ↦ W i b.toNNReal w - W i a.toNNReal w) -
          ∫ s in a..b, quarticForce K g h (y w s + additiveNoise W T w s) := by
  filter_upwards [hPath] with w hw
  intro a b ha hab hb
  have hsub : Icc a b ⊆ Icc 0 H := fun _ hs ↦ ⟨ha.trans hs.1, hs.2.trans hb⟩
  have hi := shifted_path_increment_eq_noise_sub_force K g h (y w) (additiveNoise W T w) hab
    (hw.1.mono hsub) (fun s hs ↦ hw.2 s (hsub hs))
  rw [← additiveNoise_increment_eq_scaled]
  exact hi

/-- The integrated force is an a.e. strongly measurable random variable whenever the two
physical endpoint vectors are a.e. strongly measurable. -/
theorem aestronglyMeasurable_physical_force_integral {μ : Measure Ω}
    {W : ι → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsPreBrownianReal (W i) μ)
    (T : ℝ) (K : ι → ι → ℝ) (g h : ι → ℝ) (y : Ω → ℝ → ι → ℝ) {H a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H)
    (hPath : ∀ᵐ w ∂μ, ContinuousOn (additiveNoise W T w) (Icc 0 H) ∧
      ∀ s ∈ Icc 0 H, ∀ i, HasDerivAt (fun v ↦ y w v i)
        (Pathwise.drift K g h (y w s + additiveNoise W T w s) i) s)
    (hA : AEStronglyMeasurable (fun w ↦ y w a + additiveNoise W T w a) μ)
    (hB : AEStronglyMeasurable (fun w ↦ y w b + additiveNoise W T w b) μ) :
    AEStronglyMeasurable (fun w ↦ ∫ s in a..b,
      quarticForce K g h (y w s + additiveNoise W T w s)) μ := by
  have hn (s : ℝ) : AEStronglyMeasurable (fun w ↦ additiveNoise W T w s) μ := by
    apply AEMeasurable.aestronglyMeasurable
    apply AEMeasurable.of_eval
    intro i
    exact ((hW i).aemeasurable s.toNNReal).const_mul _
  refine ((hn b).sub (hn a) |>.sub (hB.sub hA)).congr ?_
  filter_upwards [ae_physical_increment_eq_noise_sub_force W T K g h y hPath] with w hw
  have hi := (hw ha hab hb).2
  rw [← additiveNoise_increment_eq_scaled] at hi
  change (additiveNoise W T w b - additiveNoise W T w a) -
    ((y w b + additiveNoise W T w b) - (y w a + additiveNoise W T w a)) = _
  rw [hi, sub_sub_cancel]

/-- The actual real-time noise increment in the physical decomposition satisfies the
same positive-order moment bound after conversion to nonnegative time. -/
theorem additiveNoise_increment_moment_bound {μ : Measure Ω}
    {W : ι → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsPreBrownianReal (W i) μ)
    (T : ℝ) {q : ℝ} (hq : 0 < q) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Integrable (fun w ↦ ‖additiveNoise W T w b - additiveNoise W T w a‖ ^ q) μ ∧
      (∫ w, ‖additiveNoise W T w b - additiveNoise W T w a‖ ^ q ∂μ) ≤
        ((Fintype.card ι : ℝ) * |Real.sqrt (2 * T)| ^ q * ∫ x, |x| ^ q ∂gaussianReal 0 1) *
          (b - a) ^ (q / 2) := by
  have htime := Real.toNNReal_mono hab
  have h' := Brownian.scaled_increment_moment_bound W hW (Real.sqrt (2 * T)) hq htime
  have hscaled (w : Ω) : additiveNoise W T w b - additiveNoise W T w a =
      (fun i ↦ Real.sqrt (2 * T) * (W i b.toNNReal w - W i a.toNNReal w)) := by
    exact additiveNoise_increment_eq_scaled W T w a b
  simpa only [hscaled, Real.coe_toNNReal a ha, Real.coe_toNNReal b (ha.trans hab)] using h'

end C173
