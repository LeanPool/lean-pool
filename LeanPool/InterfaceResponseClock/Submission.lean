/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license
as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.InterfaceResponseClock.Falsification

namespace LeanPool.InterfaceResponseClock

public section

/-! Submission statements are generated restatements of the main
results, marked non-evidence. They differ from the paired
Challenge only in proof terms. -/

public theorem magSq_eq_one_iff_submission :
    ∀ x : Rat, respRe x ^ 2 + respIm x ^ 2 = 1 ↔ x = 0 :=
  magSq_eq_one_iff

public theorem sweet_spot_iff_submission :
    ∀ x : Rat, 0 < x → (respRe x = -respIm x ↔ x = 1) :=
  @sweet_spot_iff

public theorem sensitivity_eq_iff_submission :
    ∀ x : Rat, 2 * x = denom x ↔ x = 1 :=
  @sensitivity_eq_iff

public theorem phase_proxy_injective_submission :
    ∀ x y : Rat, respIm x * respRe y = respIm y * respRe x → x = y :=
  @phase_proxy_injective

public theorem readout_determines_x_submission :
    ∀ x y re im : Rat, re * denom x = 1 → im * denom x = -x → re * denom y = 1 → im * denom y = -y → x = y :=
  @readout_determines_x

public theorem two_frequency_single_clock_submission :
    ∀ w1 w2 x1 x2 tau : Rat, w1 ≠ 0 → x1 = w1 * tau → x1 * w2 = x2 * w1 → x2 = w2 * tau :=
  @two_frequency_single_clock

public theorem phase_interval_exact_submission :
    ∀ x a b : Rat, (a ≤ x ∧ x ≤ b) ↔ (respIm x ≤ -a * respRe x ∧ -b * respRe x ≤ respIm x) :=
  @phase_interval_exact

public theorem width_carrier_not_identifiable_submission :
    ∀ sigma c tau : Rat, clockRelation sigma c tau → 0 < sigma → 0 < c → ∃ sigma' c', sigma' ≠ sigma ∧ c' ≠ c ∧ 0 < sigma' ∧ 0 < c' ∧ clockRelation sigma' c' tau :=
  @width_carrier_not_identifiable

public theorem carrier_eq_light_iff_submission :
    ∀ sigma c cLight tau : Rat, clockRelation sigma c tau → tau ≠ 0 → (c = cLight ↔ sigma = cLight * tau) :=
  @carrier_eq_light_iff

public theorem coordinates_agree_of_carrier_submission :
    ∀ sigma c tau k w : Rat, clockRelation sigma c tau → k * c = w → k * sigma = w * tau :=
  @coordinates_agree_of_carrier

public theorem magnitude_blind_to_sign_submission :
    ∀ x : Rat, denom (-x) = denom x ∧ respIm (-x) = -respIm x ∧ respRe (-x) = respRe x :=
  @magnitude_blind_to_sign

public theorem common_mode_cancel_submission :
    ∀ z ref chaos : Pair, pairMul (pairMul z chaos) ((pairMul ref chaos).1, -(pairMul ref chaos).2) = (pairMagSq chaos * (pairMul z (ref.1, -ref.2)).1, pairMagSq chaos * (pairMul z (ref.1, -ref.2)).2) :=
  @common_mode_cancel

public theorem equal_phase_forces_equal_clocks_submission :
    ∀ w tau1 tau2 : Rat, 0 < w → respIm (probeX w tau1) * respRe (probeX w tau2) = respIm (probeX w tau2) * respRe (probeX w tau1) → tau1 = tau2 :=
  @equal_phase_forces_equal_clocks

public theorem clock_sign_decision_submission :
    ∀ w tau : Rat, 0 < w → (0 < tau ∧ respIm (probeX w tau) < 0) ∨ (tau = 0 ∧ respIm (probeX w tau) = 0) ∨ (tau < 0 ∧ 0 < respIm (probeX w tau)) :=
  @clock_sign_decision

public theorem clock_measurement_capstone_submission :
    ∀ w tau sigma c cLight : Rat, 0 < w → 0 < tau → clockRelation sigma c tau → 0 < sigma → 0 < c → (respRe (probeX w tau) = -respIm (probeX w tau) ↔ w * tau = 1) ∧ (2 * probeX w tau ≤ denom (probeX w tau)) ∧ (∀ w2, probeX w tau * w2 = probeX w2 tau * w) ∧ (∀ tau2, respIm (probeX w tau) * respRe (probeX w tau2) = respIm (probeX w tau2) * respRe (probeX w tau) → tau = tau2) ∧ (∃ sigma' c', sigma' ≠ sigma ∧ c' ≠ c ∧ 0 < sigma' ∧ 0 < c' ∧ clockRelation sigma' c' tau) ∧ (c = cLight ↔ sigma = cLight * tau) :=
  @clock_measurement_capstone

end

end LeanPool.InterfaceResponseClock
