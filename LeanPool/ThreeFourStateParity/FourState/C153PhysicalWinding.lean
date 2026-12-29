/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153CircleGap

public import Mathlib.Topology.Covering.FundamentalGroupCircle

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
/-! # Winding of the actual C153 four-state stationary observation -/

@[expose] public section

noncomputable section
open scoped lp NNReal Topology unitInterval Matrix.Norms.Operator
open Filter

namespace C153.SharpWitness

open IntegerSmoothing FastSmoothing SlowParity FastDefect

/-- The explicit logarithmic phase of the two actual physical factors
after the strictly positive slow prefactor is split off. -/
def jointPhaseComplex (s : ℝ≥0) (θ : ℝ) : ℂ :=
  (Real.pi : ℂ) * slowW θ + Complex.log (slowH θ) +
    lambdaFast s (slowZ θ) + Complex.log (fastH s (slowZ θ))

/-- The continuous real argument lifting the physical four-state Fourier path. -/
def jointPhase (s : ℝ≥0) (θ : ℝ) : ℝ := (jointPhaseComplex s θ).im

private theorem ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
  intro h
  rw [h, Complex.zero_re] at hz
  exact lt_irrefl _ hz

/-- The lift is linked to the literal observed (22) matrix, not to an
abstract surrogate loop or to a principal argument at the endpoint. -/
theorem physicalOne_eq_phase_factor {s : ℝ≥0} (hs : 6 ≤ s) {θ : ℝ} (hθ : θ ∈ slowAngles) :
    physicalOne s (slowZ θ) =
      ((Real.exp (-Real.pi) * (1 + Real.cos θ) / 2 : ℝ) : ℂ) *
        Complex.exp (jointPhaseComplex s θ) := by
  have hslow := ne_zero_of_re_pos (slowH_re_pos hθ)
  have hfast := ne_zero_of_re_pos (fastH_re_pos hs (slowZ_norm θ).le)
  rw [physicalOne_factors (s_pos_of_six hs) (slowZ_norm θ), slow_timeOne_factored hθ,
    fast_timeOne_factored hs (slowZ_norm θ), jointPhaseComplex]
  simp only [Complex.exp_add, Complex.exp_log hslow, Complex.exp_log hfast]
  ring

theorem jointPhase_matches_actual_arg {s : ℝ≥0} (hs : 6 ≤ s) {θ : ℝ} (hθ : θ ∈ slowAngles) :
    (jointPhase s θ : Real.Angle) = (Complex.arg (physicalOne s (slowZ θ)) : Real.Angle) := by
  have hc := Real.cos_nonneg_of_mem_Icc hθ
  have hr : 0 < Real.exp (-Real.pi) * (1 + Real.cos θ) / 2 := by positivity
  rw [physicalOne_eq_phase_factor hs hθ, Complex.arg_ofReal_mul _ hr, Complex.arg_exp,
    Real.Angle.coe_toIocMod]
  rfl

private theorem fastAlong_root_continuous {s : ℝ≥0} (hs : 6 ≤ s) :
    Continuous (fun θ : ℝ ↦ wFast s (slowZ θ)) := by
  have hd : Continuous (fastDiscriminant s) := by unfold fastDiscriminant; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro θ
  have hsqrt : ContinuousAt Complex.sqrt (fastDiscriminant s (slowZ θ)) :=
    Complex.continuousAt_sqrt (.inl (fastDiscriminant_re_pos hs (slowZ_norm θ).le).le)
  simp only [wFast_eq_sqrt]
  have hf : ContinuousAt (fun u : ℝ ↦ fastDiscriminant s (slowZ u)) θ :=
    (hd.comp slowZ_continuous).continuousAt
  exact hsqrt.comp (f := fun u : ℝ ↦ fastDiscriminant s (slowZ u)) hf

private theorem fastAlong_lambda_continuous {s : ℝ≥0} (hs : 6 ≤ s) :
    Continuous (fun θ : ℝ ↦ lambdaFast s (slowZ θ)) := by
  unfold lambdaFast fastLead
  exact continuous_const.mul ((fastAlong_root_continuous hs).sub continuous_const)

private theorem fastAlong_H_continuous {s : ℝ≥0} (hs : 6 ≤ s) :
    Continuous (fun θ : ℝ ↦ fastH s (slowZ θ)) := by
  have hw := fastAlong_root_continuous hs
  have ha : Continuous (fastNumerator (familyP s)) := by unfold fastNumerator; fun_prop
  have ht : Continuous (fun θ : ℝ ↦ etaFast s (slowZ θ)) := by
    change Continuous (fun θ : ℝ ↦
      (fastNumerator (familyP s) (slowZ θ) / wFast s (slowZ θ) - 1) / 2)
    exact (((ha.comp slowZ_continuous).div hw
      (fun θ ↦ wFast_ne_zero hs (slowZ_norm θ).le)).sub continuous_const).div_const _
  have he : Continuous (fun θ : ℝ ↦ -(attemptRate s : ℂ) * wFast s (slowZ θ)) :=
    continuous_const.mul hw
  have hE := he.cexp
  unfold fastH
  exact continuous_const.add (ht.mul (continuous_const.sub hE))

theorem jointPhase_continuousOn {s : ℝ≥0} (hs : 6 ≤ s) :
    ContinuousOn (jointPhase s) slowAngles := by
  have hW : Continuous (fun θ : ℝ ↦ (Real.pi : ℂ) * slowW θ) :=
    continuous_const.mul slowW_continuous
  have hS := slowH_continuousOn.clog (fun θ hθ ↦ Complex.mem_slitPlane_iff.mpr
    (.inl (slowH_re_pos hθ)))
  have hF := (fastAlong_H_continuous hs).clog (fun θ ↦ Complex.mem_slitPlane_iff.mpr
    (.inl (fastH_re_pos hs (slowZ_norm θ).le)))
  exact Complex.continuous_im.comp_continuousOn
    (((hW.continuousOn.add hS).add
      (fastAlong_lambda_continuous hs).continuousOn).add hF.continuousOn)

/-- The two endpoints are not omitted. Slow contributes 2π; both true
fast terms have the same endpoint values, and slowH=2 at each endpoint. -/
theorem jointPhase_endpoint_change (s : ℝ≥0) :
    jointPhase s (Real.pi / 2) - jointPhase s (-(Real.pi / 2)) = 2 * Real.pi := by
  unfold jointPhase jointPhaseComplex
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    slowW_im, slowZ_left, slowZ_right, slowH_left, slowH_right,
    Real.sin_pi_div_two, Real.sin_neg, mul_one]
  ring

/-- Parameterization of the closed counterclockwise circle lap. -/
def thetaLap (t : unitInterval) : ℝ := (2 * (t : ℝ) - 1) * (Real.pi / 2)

theorem thetaLap_mem (t : unitInterval) : thetaLap t ∈ slowAngles := by
  have h₀ := unitInterval.nonneg t
  have h₁ := unitInterval.le_one t
  have ha := mul_nonneg h₀ Real.pi_pos.le
  have hb := mul_nonneg (sub_nonneg.mpr h₁) Real.pi_pos.le
  change -(Real.pi / 2) ≤ thetaLap t ∧ thetaLap t ≤ Real.pi / 2
  constructor <;> unfold thetaLap <;> nlinarith

@[simp] theorem thetaLap_zero : thetaLap 0 = -(Real.pi / 2) := by
  unfold thetaLap
  norm_num

@[simp] theorem thetaLap_one : thetaLap 1 = Real.pi / 2 := by
  unfold thetaLap
  norm_num

theorem thetaLap_continuous : Continuous thetaLap := by unfold thetaLap; fun_prop

/-- The domain actually traverses one forward circle lap, from −π to π. -/
theorem thetaLap_circle_parameter (t : unitInterval) :
    slowZ (thetaLap t) = Complex.exp (((2 * Real.pi * (t : ℝ) - Real.pi : ℝ) : ℂ) * Complex.I) := by
  rw [slowZ, thetaLap]
  congr 1
  push_cast
  ring

/-- The actual initial and final values coincide at the negative-parity
observation of the very same model. -/
theorem physicalLap_endpoint_values {s : ℝ≥0} (hs : 0 < s) :
    physicalOne s (slowZ (thetaLap 0)) = timeOneParity s ∧
      physicalOne s (slowZ (thetaLap 1)) = timeOneParity s := by
  simp only [thetaLap_zero, thetaLap_one, slowZ_left, slowZ_right,
    physicalOne_atParity hs, and_self]

/-- A map into the additive circle represented by the actual argument,
based at the physical negative-parity value. -/
def physicalArgumentLoop (s : ℝ≥0) (hs : 6 ≤ s) :
    Path (Complex.arg (physicalOne s (-1)) : Real.Angle)
      (Complex.arg (physicalOne s (-1)) : Real.Angle) where
  toFun t := (Complex.arg (physicalOne s (slowZ (thetaLap t))) : Real.Angle)
  continuous_toFun := by
    have hp := (jointPhase_continuousOn hs).comp_continuous thetaLap_continuous thetaLap_mem
    have hc := Real.Angle.continuous_coe.comp hp
    exact hc.congr (fun t ↦ jointPhase_matches_actual_arg hs (thetaLap_mem t))
  source' := by rw [thetaLap_zero, slowZ_left]
  target' := by rw [thetaLap_one, slowZ_right]

/-- Under the canonical additive-angle homeomorphism, this is exactly the
normalized complex physical observation, not just a loop with the same
endpoints. -/
theorem physicalArgumentLoop_normalizes (s : ℝ≥0) (hs : 6 ≤ s) (t : unitInterval) :
    (AddCircle.homeomorphCircle' (physicalArgumentLoop s hs t) : ℂ) =
      physicalOne s (slowZ (thetaLap t)) / (‖physicalOne s (slowZ (thetaLap t))‖ : ℂ) := by
  let f := physicalOne s (slowZ (thetaLap t))
  have hn : f ≠ 0 := physicalOne_nonzero hs (slowZ_norm _)
  change (AddCircle.homeomorphCircle' ((Complex.arg f : ℝ) : AddCircle (2 * Real.pi)) : ℂ) =
    f / (‖f‖ : ℂ)
  rw [AddCircle.homeomorphCircle'_apply_mk, Circle.coe_exp]
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))).mpr
  rw [mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I f

/-- Explicit continuous real lift of the actual argument loop. -/
def physicalArgumentLift (s : ℝ≥0) (hs : 6 ≤ s) : C(unitInterval, ℝ) where
  toFun t := jointPhase s (thetaLap t)
  continuous_toFun := (jointPhase_continuousOn hs).comp_continuous thetaLap_continuous thetaLap_mem

theorem physicalArgumentLift_projects (s : ℝ≥0) (hs : 6 ≤ s) :
    (fun x : ℝ ↦ (x : Real.Angle)) ∘ physicalArgumentLift s hs = physicalArgumentLoop s hs := by
  funext t
  exact jointPhase_matches_actual_arg hs (thetaLap_mem t)

/-- The winding number of the original normalized Fourier curve under
the usual counterclockwise orientation. Real.Angle is AddCircle (2π). -/
def physicalWinding (s : ℝ≥0) (hs : 6 ≤ s) : ℤ := by
  letI : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩
  exact AddCircle.windingNumber (.of (.mk (physicalArgumentLoop s hs)))

theorem theorem6_winding {s : ℝ≥0} (hs : 6 ≤ s) : physicalWinding s hs = 1 := by
  let : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩
  have h := AddCircle.windingNumber_eq_div (physicalArgumentLoop s hs)
    (physicalArgumentLift s hs) (physicalArgumentLift_projects s hs)
  change (physicalWinding s hs : ℝ) =
    (jointPhase s (thetaLap 1) - jointPhase s (thetaLap 0)) / (2 * Real.pi) at h
  rw [thetaLap_one, thetaLap_zero, jointPhase_endpoint_change, div_self (by positivity)] at h
  exact_mod_cast h

end C153.SharpWitness
