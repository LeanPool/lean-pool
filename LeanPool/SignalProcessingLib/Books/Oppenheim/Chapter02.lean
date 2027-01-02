/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Books.Oppenheim.Examples02
public import LeanPool.SignalProcessingLib.Systems.DTLTIProperties
public import LeanPool.SignalProcessingLib.Systems.CTLTIProperties
public import LeanPool.SignalProcessingLib.Systems.DifferenceEquations
public import LeanPool.SignalProcessingLib.Systems.DifferentialEquations
public import LeanPool.SignalProcessingLib.Signals.SingularityFunctions

/-!
# Signals and Systems, Chapter 2

A companion to A. V. Oppenheim, A. S. Willsky and S. H. Nawab, second edition.
Reusable definitions and theorems live in the topic modules. This file and
`Examples02` connect them across Sections 2.1 through 2.5.

* 2.1 Discrete-time LTI systems — `HasDTConv`, `hasDTConv_of_rightSided`,
  and `hasDTConv_rightGeometric_step`.
* 2.2 Continuous-time LTI systems — `HasCTConv`, `hasCTConv_of_finiteEnergy`,
  and `hasCTConv_ctPulse_self`.
* 2.3 Properties of LTI systems — `dtConv_assoc_of_bounded_summable`,
  `dtConv_not_associative_counterexample`, `summable_impulse_of_uniform_bibo`,
  and `integrable_of_hasCTConv_bounded`.
* 2.4 Difference and differential equations — `initialRestSol_solves`,
  `nonzero_initial_state_breaks_lti`, `firstOrder_initialRest_eq_conv`,
  and `hasDTConv_zpow_eigenfunction` / `hasCTConv_exp_eigenfunction`.
* 2.5 Singularity functions — `ctParabolic_weak_derivative`,
  `ctStep_weak_second_derivative`, and `hasCTConv_ctRamp_ctStep`.
-/

@[expose] public section

namespace SignalProcessingLib.Books.Oppenheim.Chapter02

/-- An `ℓ¹` impulse response yields a causal, stable, time-invariant convolution
system whose memorylessness holds iff it vanishes away from zero. -/
theorem dt_lti_summary {h : DTSignal ℝ} (hh : Summable (fun k => ‖h k‖))
    (hc : ∀ n < 0, h n = 0) :
    TimeInvariant (dtConvSystem h) ∧ Causal (dtConvSystem h) ∧
      BIBOStable (dtConvSystem h) ∧ (Memoryless (dtConvSystem h) ↔ ∀ n ≠ 0, h n = 0) :=
  ⟨timeInvariant_dtConvSystem h, (causal_dtConvSystem_iff h).2 hc,
    biboStable_dtConvSystem hh, memoryless_dtConvSystem_iff h⟩

/-- Finite-energy continuous waveforms always admit a pointwise convolution bounded
by the geometric mean of their energies, whereas `L¹` integrability governs
bounded-input stability. -/
theorem ct_convolution_modes {x h : CTSignal ℝ} {E F : ℝ}
    (hx : HasCTEnergy x E) (hh : HasCTEnergy h F) (mx : Measurable x) (mh : Measurable h)
    (t : ℝ) :
    ∃ v, HasCTConvAt x h t v ∧ v ^ 2 ≤ E * F :=
  hasCTConv_of_finiteEnergy hx hh mx mh t

/-- Under causal initial rest, both first-order discrete recurrences and
continuous first-order differential equations match causal exponential convolutions. -/
theorem firstOrder_causal_convolutions {α β a b : ℝ}
    {xd yd : DTSignal ℝ} {xc yc : CTSignal ℝ}
    (hd : Recurrence α β xd yd) (hxd : ∀ n < (0 : ℤ), xd n = 0)
    (hyd : ∀ n < (0 : ℤ), yd n = 0)
    (hc : FirstOrder a b xc yc) (hxc_cont : Continuous xc)
    (hxc : ∀ t < 0, xc t = 0) (hyc : ∀ t < 0, yc t = 0) :
    HasDTConv xd (β • rightGeometric α) yd ∧ HasCTConv xc (b • rightExponential a) yc :=
  ⟨recurrence_initialRest_eq_conv hd hxd hyd,
    firstOrder_initialRest_eq_conv hc hxc_cont hxc hyc⟩

/-- Running integrals realized by step convolution invert the weak derivative chain
from unit step to ramp to parabolic. -/
theorem singularity_chain (a : ℝ) :
    HasWeakDerivative (ctParabolic a) (fun φ => ∫ t, ctRamp a t * φ t) ∧
      HasWeakDerivative (ctRamp a) (fun φ => ∫ t, shift a ctStep t * φ t) ∧
      HasWeakSecondDerivative (shift a ctStep) (ctDoublet a) ∧
      HasCTConv ctStep ctStep (ctRamp 0) ∧
      HasCTConv (ctRamp 0) ctStep (ctParabolic 0) :=
  ⟨ctParabolic_weak_derivative a, ctRamp_weak_derivative a,
    ctStep_weak_second_derivative a, hasCTConv_ctStep_ctStep, hasCTConv_ctRamp_ctStep⟩

end SignalProcessingLib.Books.Oppenheim.Chapter02
