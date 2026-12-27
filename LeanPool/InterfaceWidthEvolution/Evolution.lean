/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.InterfaceWidthEvolution.Basic

import Mathlib.Tactic.Ring

/-! # Layer evolution

The specified dynamics: internal amplitude `x`, incident
stream `a : Nat → Rat`, width parameter `q = k * w ≥ 0`.
One step replaces `x` by the width-weighted average
`(q * x + a) / (1 + q)`; the reflected and transmitted
outputs of the step are the sharp coefficients times the
new internal amplitude. At `q = 0` this is the sharp law
in one step. At positive `q` the state retains a fraction
`retention q = q / (1 + q)` of itself each step, which is
the mechanism that spreads and attenuates the response.
Candidate only; physical realization remains open.
-/

namespace LeanPool.InterfaceWidthEvolution

public section

/-- One layer step: width-weighted average of the internal
amplitude and the incident amplitude.
-/
@[expose] def stepLayer (q x a : Rat) : Rat :=
  (q * x + a) / (1 + q)

/-- Iterated layer evolution under an incident stream,
starting from internal amplitude `x0`.
-/
@[expose] def evolve (q : Rat) (a : Nat → Rat)
    (x0 : Rat) : Nat → Rat
  | 0 => x0
  | t + 1 => stepLayer q (evolve q a x0 t) (a t)

/-- Reflected output at step `t`: sharp coefficient times
the internal amplitude after that step.
-/
@[expose] def reflected (zL zR q : Rat)
    (a : Nat → Rat) (x0 : Rat) (t : Nat) : Rat :=
  reflCoeff zL zR * evolve q a x0 (t + 1)

/-- Transmitted output at step `t`. -/
@[expose] def transmitted (zL zR q : Rat)
    (a : Nat → Rat) (x0 : Rat) (t : Nat) : Rat :=
  transCoeff zL zR * evolve q a x0 (t + 1)

/-- Stored layer energy at internal amplitude `x`. -/
@[expose] def storage (zL q x : Rat) : Rat :=
  q * x * x / zL

/-- Dissipation in one step, the unresolved internal
degrees of the layer absorbing the mismatch `a - x`.
-/
@[expose] def dissipation (zL q x a : Rat) : Rat :=
  q * (a - x) * (a - x) / ((1 + q) * zL)

/-- Incident flux of amplitude `a` in the left medium. -/
@[expose] def inFlux (zL a : Rat) : Rat := a * a / zL

/-- Outgoing flux (reflected plus transmitted) produced
from internal amplitude `x`.
-/
@[expose] def outFlux (zL zR x : Rat) : Rat :=
  (reflCoeff zL zR * x) * (reflCoeff zL zR * x) / zL
    + (transCoeff zL zR * x)
        * (transCoeff zL zR * x) / zR

theorem evolve_zero (q : Rat) (a : Nat → Rat)
    (x0 : Rat) : evolve q a x0 0 = x0 := rfl

theorem evolve_succ (q : Rat) (a : Nat → Rat)
    (x0 : Rat) (t : Nat) :
    evolve q a x0 (t + 1)
      = stepLayer q (evolve q a x0 t) (a t) := rfl

theorem stepLayer_eq_retention {q : Rat}
    (x a : Rat) :
    stepLayer q x a
      = retention q * x + atten q * a := by
  simp only [stepLayer, retention, atten, LeanPool.BounceInterface.atten]
  rw [add_div]
  ring

theorem evolve_succ_retention {q : Rat}
    (a : Nat → Rat) (x0 : Rat) (t : Nat) :
    evolve q a x0 (t + 1)
      = retention q * evolve q a x0 t
        + atten q * a t := by
  rw [evolve_succ, stepLayer_eq_retention]

theorem stepLayer_zero_width (x a : Rat) :
    stepLayer 0 x a = a := by
  simp only [stepLayer]
  grind

theorem stepLayer_fixed {q : Rat} (hq : 0 ≤ q) (a : Rat) :
    stepLayer q a a = a := by
  simp only [stepLayer]
  have h : (1 + q) ≠ 0 := one_add_q_ne hq
  grind

theorem stepLayer_sub {q : Rat}
    (x y a : Rat) :
    stepLayer q x a - stepLayer q y a
      = retention q * (x - y) := by
  simp only [stepLayer_eq_retention]
  ring

theorem stepLayer_add {q : Rat}
    (x y a b : Rat) :
    stepLayer q (x + y) (a + b)
      = stepLayer q x a + stepLayer q y b := by
  simp only [stepLayer_eq_retention]
  ring

theorem stepLayer_scale {q : Rat}
    (c x a : Rat) :
    stepLayer q (c * x) (c * a)
      = c * stepLayer q x a := by
  simp only [stepLayer_eq_retention]
  ring

theorem stepLayer_zero {q : Rat} :
    stepLayer q 0 0 = 0 := by
  rw [stepLayer_eq_retention]
  grind

theorem evolve_add {q : Rat}
    (a b : Nat → Rat) (x0 y0 : Rat) (t : Nat) :
    evolve q (fun s => a s + b s) (x0 + y0) t
      = evolve q a x0 t + evolve q b y0 t := by
  induction t with
  | zero => simp only [evolve_zero]
  | succ k ih =>
    rw [evolve_succ, evolve_succ, evolve_succ, ih]
    exact stepLayer_add _ _ _ _

theorem evolve_scale {q : Rat}
    (c : Rat) (a : Nat → Rat) (x0 : Rat) (t : Nat) :
    evolve q (fun s => c * a s) (c * x0) t
      = c * evolve q a x0 t := by
  induction t with
  | zero => simp only [evolve_zero]
  | succ k ih =>
    rw [evolve_succ, evolve_succ, ih]
    exact stepLayer_scale c _ _

theorem evolve_zero_stream {q : Rat}
    (t : Nat) :
    evolve q (fun _ => 0) 0 t = 0 := by
  induction t with
  | zero => simp only [evolve_zero]
  | succ k ih =>
    rw [evolve_succ, ih]
    exact stepLayer_zero

/-- Same stream, different initial states: the difference
decays by exactly the retention power. This is the
contraction that makes steady and oscillatory attainment
quantitative.
-/
theorem evolve_sub_same_stream {q : Rat}
    (a : Nat → Rat) (x0 y0 : Rat) (t : Nat) :
    evolve q a x0 t - evolve q a y0 t
      = powR (retention q) t * (x0 - y0) := by
  induction t with
  | zero =>
    simp only [evolve_zero, powR_zero]
    grind
  | succ k ih =>
    rw [evolve_succ, evolve_succ, stepLayer_sub,
      ih, powR_succ]
    grind

theorem evolve_abs_sub_same_stream {q : Rat}
    (hq : 0 ≤ q) (a : Nat → Rat) (x0 y0 : Rat)
    (t : Nat) :
    abs (evolve q a x0 t - evolve q a y0 t)
      = powR (retention q) t * abs (x0 - y0) := by
  rw [evolve_sub_same_stream, abs_mul,
    abs_of_nonneg (pow_nonneg (retention_nonneg hq)  t)]

theorem evolve_contraction_le {q : Rat} (hq : 0 ≤ q)
    (a : Nat → Rat) (x0 y0 : Rat) (t : Nat) :
    abs (evolve q a x0 t - evolve q a y0 t)
      ≤ abs (x0 - y0) := by
  rw [evolve_abs_sub_same_stream hq]
  have h1 : powR (retention q) t ≤ 1 :=
    powR_le_one (retention_nonneg hq)
      (by have h := retention_lt_one hq; grind) t
  have h2 := abs_nonneg (x0 - y0)
  have h3 : 0 ≤ (1 - powR (retention q) t)
      * abs (x0 - y0) :=
    Rat.mul_nonneg (by grind) h2
  grind

theorem evolve_strict_contraction {q : Rat}
    (hq : 0 ≤ q) (a : Nat → Rat) {x0 y0 : Rat}
    (hxy : x0 ≠ y0) {t : Nat} (ht : 0 < t) :
    abs (evolve q a x0 t - evolve q a y0 t)
      < abs (x0 - y0) := by
  rw [evolve_abs_sub_same_stream hq]
  have h1 : powR (retention q) t < 1 :=
    powR_lt_one (retention_nonneg hq)
      (retention_lt_one hq) ht
  have h2 : 0 < abs (x0 - y0) :=
    abs_pos.mpr (by grind)
  have h3 : 0 < (1 - powR (retention q) t)
      * abs (x0 - y0) :=
    Rat.mul_pos (by grind) h2
  grind

/-- Causality: the state at time `t` depends only on the
initial state and incident amplitudes before `t`.
-/
theorem evolve_depends_on_past {q : Rat}
    (a b : Nat → Rat) (x0 : Rat) (t : Nat)
    (h : ∀ s, s < t → a s = b s) :
    evolve q a x0 t = evolve q b x0 t := by
  induction t with
  | zero => simp only [evolve_zero]
  | succ k ih =>
    rw [evolve_succ, evolve_succ,
      ih (fun s hs => h s (by omega)),
      h k (by omega)]

theorem evolve_eq_zero_of_quiet {q : Rat}
    (a : Nat → Rat) (t : Nat)
    (h : ∀ s, s < t → a s = 0) :
    evolve q a 0 t = 0 :=
  (evolve_depends_on_past a (fun _ => 0) 0 t h).trans (evolve_zero_stream t)

theorem no_output_before_arrival {zL zR q : Rat} (a : Nat → Rat) (t : Nat)
    (h : ∀ s, s ≤ t → a s = 0) :
    reflected zL zR q a 0 t = 0
      ∧ transmitted zL zR q a 0 t = 0 := by
  have h1 : evolve q a 0 (t + 1) = 0 :=
    evolve_eq_zero_of_quiet a (t + 1)
      (fun s hs => h s (by omega))
  simp only [reflected, transmitted, h1]
  constructor <;> grind

/-- Bounded incident stream, bounded state: the internal
amplitude is a convex combination at every step, so it
never exceeds the larger of the initial magnitude and the
stream bound, with the exact retention-power weight.
-/
theorem evolve_abs_le {q : Rat} (hq : 0 ≤ q)
    (a : Nat → Rat) (x0 M : Rat)
    (ha : ∀ s, abs (a s) ≤ M) (t : Nat) :
    abs (evolve q a x0 t)
      ≤ powR (retention q) t * abs x0
        + (1 - powR (retention q) t) * M := by
  induction t with
  | zero =>
    simp only [evolve_zero, powR_zero]
    grind
  | succ k ih =>
    rw [evolve_succ_retention]
    have h1 : abs (retention q * evolve q a x0 k
        + atten q * a k)
        ≤ abs (retention q * evolve q a x0 k)
          + abs (atten q * a k) := abs_add_le _ _
    rw [abs_mul, abs_mul,
      abs_of_nonneg (retention_nonneg hq),
      abs_of_nonneg (show (0 : Rat) ≤ atten q by
        have h := atten_pos hq; grind)] at h1
    have h2 : retention q * abs (evolve q a x0 k)
        ≤ retention q
          * (powR (retention q) k * abs x0
            + (1 - powR (retention q) k) * M) := by
      have h3 : 0 ≤ retention q
          * ((powR (retention q) k * abs x0
              + (1 - powR (retention q) k) * M)
            - abs (evolve q a x0 k)) :=
        Rat.mul_nonneg (retention_nonneg hq) (by grind)
      grind
    have h3 : atten q * abs (a k) ≤ atten q * M := by
      have h4 : 0 ≤ atten q * (M - abs (a k)) :=
        Rat.mul_nonneg (by have h := atten_pos hq; grind)
          (by have h5 := ha k; grind)
      grind
    have h4 := retention_add_atten hq
    have h5 : (retention q + atten q) * M = M := by
      rw [h4]; grind
    have h6 : retention q
          * (powR (retention q) k * abs x0
            + (1 - powR (retention q) k) * M)
          + atten q * M
        = retention q * powR (retention q) k * abs x0
          + (1 - retention q * powR (retention q) k)
            * M := by
      have e1 : retention q
            * ((1 - powR (retention q) k) * M)
          = retention q * M
            - retention q * powR (retention q) k * M := by
        grind
      grind
    rw [powR_succ]
    grind

theorem reflected_abs_le {zL zR q : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (hq : 0 ≤ q)
    (a : Nat → Rat) (x0 M : Rat)
    (ha : ∀ s, abs (a s) ≤ M) (t : Nat) :
    abs (reflected zL zR q a x0 t)
      ≤ powR (retention q) (t + 1) * abs x0
        + (1 - powR (retention q) (t + 1)) * M := by
  have h1 := evolve_abs_le hq a x0 M ha (t + 1)
  have h2 : abs (reflected zL zR q a x0 t)
      ≤ abs (evolve q a x0 (t + 1)) := by
    simp only [reflected]
    rw [abs_mul]
    have h3 : abs (reflCoeff zL zR) ≤ 1 := by
      have h := refl_abs_lt_one hL hR
      grind
    have h4 := abs_nonneg (evolve q a x0 (t + 1))
    have h5 : 0 ≤ (1 - abs (reflCoeff zL zR))
        * abs (evolve q a x0 (t + 1)) :=
      Rat.mul_nonneg (by grind) h4
    grind
  grind

/-! ## Energy bookkeeping -/

theorem storage_nonneg {zL q : Rat}
    (hL : 0 < zL) (hq : 0 ≤ q) (x : Rat) :
    0 ≤ storage zL q x := by
  simp only [storage]
  apply div_nonneg_of_nonneg_of_pos _ hL
  have h1 : q * x * x = q * (x * x) := by grind
  rw [h1]
  exact Rat.mul_nonneg hq (sq_nonneg x)

theorem dissipation_nonneg {zL q : Rat}
    (hL : 0 < zL) (hq : 0 ≤ q) (x a : Rat) :
    0 ≤ dissipation zL q x a := by
  simp only [dissipation]
  apply div_nonneg_of_nonneg_of_pos _
    (Rat.mul_pos (one_add_q_pos hq) hL)
  have h1 : q * (a - x) * (a - x)
      = q * ((a - x) * (a - x)) := by grind
  rw [h1]
  exact Rat.mul_nonneg hq (sq_nonneg _)

theorem outFlux_eq {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (x : Rat) :
    outFlux zL zR x = x * x / zL := by
  simp only [outFlux]
  exact sharp_flux_identity hL hR x

theorem outFlux_nonneg {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (x : Rat) :
    0 ≤ outFlux zL zR x := by
  rw [outFlux_eq hL hR]
  exact div_nonneg_of_nonneg_of_pos (sq_nonneg x) hL

theorem inFlux_nonneg {zL : Rat} (hL : 0 < zL)
    (a : Rat) : 0 ≤ inFlux zL a :=
  div_nonneg_of_nonneg_of_pos (sq_nonneg a) hL

/-- Exact one-step energy balance: incident flux equals
outgoing flux plus stored-energy change plus dissipation.
Nothing is created or lost silently; the attenuation of
the outgoing train is paid for by storage and the declared
dissipation term.
-/
theorem energy_balance_step {zL zR q : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (hq : 0 ≤ q)
    (x a : Rat) :
    inFlux zL a
      = outFlux zL zR (stepLayer q x a)
        + (storage zL q (stepLayer q x a)
          - storage zL q x)
        + dissipation zL q x a := by
  rw [outFlux_eq hL hR]
  simp only [inFlux, storage, dissipation, stepLayer]
  have h1 : zL ≠ 0 := by grind
  have h2 : (1 + q) ≠ 0 := one_add_q_ne hq
  grind

theorem outFlux_step_le {zL zR q : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (hq : 0 ≤ q)
    (x a : Rat) :
    outFlux zL zR (stepLayer q x a)
      ≤ inFlux zL a + storage zL q x := by
  have h1 := energy_balance_step hL hR hq x a
  have h2 := storage_nonneg hL hq (stepLayer q x a)
  have h3 := dissipation_nonneg hL hq x a
  grind

/-- Summed energy balance over `n` steps, telescoping the
storage term.
-/
theorem energy_balance_sum {zL zR q : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (hq : 0 ≤ q)
    (a : Nat → Rat) (x0 : Rat) (n : Nat) :
    sumR (fun t => inFlux zL (a t)) n
      = sumR (fun t => outFlux zL zR
            (evolve q a x0 (t + 1))) n
        + (storage zL q (evolve q a x0 n)
          - storage zL q x0)
        + sumR (fun t => dissipation zL q
            (evolve q a x0 t) (a t)) n := by
  induction n with
  | zero =>
    simp only [sumR_zero, evolve_zero]
    grind
  | succ k ih =>
    rw [sumR_succ, sumR_succ, sumR_succ, ih,
      evolve_succ]
    have h1 := energy_balance_step hL hR hq
      (evolve q a x0 k) (a k)
    grind

theorem total_outFlux_le {zL zR q : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (hq : 0 ≤ q)
    (a : Nat → Rat) (x0 : Rat) (n : Nat) :
    sumR (fun t => outFlux zL zR
          (evolve q a x0 (t + 1))) n
      ≤ sumR (fun t => inFlux zL (a t)) n
        + storage zL q x0 := by
  have h1 := energy_balance_sum hL hR hq a x0 n
  have h2 := storage_nonneg hL hq (evolve q a x0 n)
  have h3 : 0 ≤ sumR (fun t => dissipation zL q
      (evolve q a x0 t) (a t)) n :=
    sumR_nonneg
      (fun t => dissipation_nonneg hL hq _ _) n
  grind

/-- Impedance-weighted squared deviation of the reflected and transmitted outputs from the
instantaneous sharp-interface outputs. -/
@[expose] def sharpOutputError (zL zR q : Rat) (a : Nat → Rat) (x0 : Rat) (t : Nat) : Rat :=
  (reflected zL zR q a x0 t - reflCoeff zL zR * a t) ^ 2 / zL +
    (transmitted zL zR q a x0 t - transCoeff zL zR * a t) ^ 2 / zR

private theorem sharpOutputError_eq_outFlux (zL zR q : Rat) (a : Nat → Rat) (x0 : Rat)
    (t : Nat) :
    sharpOutputError zL zR q a x0 t = outFlux zL zR (evolve q a x0 (t + 1) - a t) := by
  simp only [sharpOutputError, reflected, transmitted, outFlux, pow_two, ← mul_sub]

private theorem sharpOutputError_eq_dissipation {zL zR q : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (hq : 0 ≤ q) (a : Nat → Rat) (x0 : Rat) (t : Nat) :
    sharpOutputError zL zR q a x0 t =
      retention q * dissipation zL q (evolve q a x0 t) (a t) := by
  rw [sharpOutputError_eq_outFlux, outFlux_eq hL hR, evolve_succ]
  simp only [retention, dissipation, stepLayer]
  have positiveWidthDenominator := one_add_q_ne hq
  have nonzeroLeftImpedance := ne_of_gt hL
  grind

/-- Incident first differences. The first sample is measured relative to the initial state
to include any mismatch at the start of the observation. -/
@[expose] def incidentIncrement (a : Nat → Rat) (x0 : Rat) : Nat → Rat
  | 0 => a 0 - x0
  | t + 1 => a (t + 1) - a t

private theorem evolve_increment {q : Rat} (hq : 0 ≤ q)
    (a : Nat → Rat) (x0 : Rat) (t : Nat) :
    evolve q a x0 (t + 1) - evolve q a x0 t =
      evolve q (incidentIncrement a x0) 0 (t + 1) := by
  induction t with
  | zero =>
    simp only [evolve_succ, evolve_zero, incidentIncrement, stepLayer]
    have denominator := one_add_q_ne hq
    grind
  | succ t ih =>
    change stepLayer q (evolve q a x0 (t + 1)) (a (t + 1)) -
        stepLayer q (evolve q a x0 t) (a t) =
      stepLayer q (evolve q (incidentIncrement a x0) 0 (t + 1)) (a (t + 1) - a t)
    rw [← ih]
    simp only [stepLayer_eq_retention]
    ring

private theorem stepLayer_sub_input {q : Rat} (hq : 0 ≤ q) (x a : Rat) :
    stepLayer q x a - a = -q * (stepLayer q x a - x) := by
  simp only [stepLayer]
  have denominator := one_add_q_ne hq
  grind

/-- On any finite observation interval, the summed squared deviation from the instantaneous
sharp outputs is the retention factor times the dissipated energy. It is bounded by the
squared width parameter times the incident first-difference energy. -/
theorem sharp_output_error_energy {zL zR q : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (hq : 0 ≤ q) (a : Nat → Rat) (x0 : Rat) (n : Nat) :
    sumR (sharpOutputError zL zR q a x0) n =
      retention q * sumR (fun t => dissipation zL q (evolve q a x0 t) (a t)) n ∧
    sumR (sharpOutputError zL zR q a x0) n ≤
      q ^ 2 * sumR (fun t => inFlux zL (incidentIncrement a x0 t)) n := by
  constructor
  · rw [sumR_ext (sharpOutputError_eq_dissipation hL hR hq a x0), sumR_scale]
  · have pointwise (t : Nat) :
        sharpOutputError zL zR q a x0 t =
          q ^ 2 * outFlux zL zR (evolve q (incidentIncrement a x0) 0 (t + 1)) := by
      rw [sharpOutputError_eq_outFlux, outFlux_eq hL hR, outFlux_eq hL hR,
        ← evolve_increment hq, evolve_succ q a x0 t, stepLayer_sub_input hq]
      ring
    rw [sumR_ext pointwise, sumR_scale]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq 2)
    simpa only [storage, mul_zero, zero_div, add_zero] using
      total_outFlux_le hL hR hq (incidentIncrement a x0) 0 n

/-- Zero width recovers the sharp law in one step, from
any internal state: the layer forgets itself.
-/
theorem zero_width_outputs (zL zR : Rat)
    (a : Nat → Rat) (x0 : Rat) (t : Nat) :
    reflected zL zR 0 a x0 t = reflCoeff zL zR * a t
      ∧ transmitted zL zR 0 a x0 t
        = transCoeff zL zR * a t := by
  have h1 : evolve 0 a x0 (t + 1) = a t := by
    rw [evolve_succ, stepLayer_zero_width]
  constructor
  · simp only [reflected, h1]
  · simp only [transmitted, h1]

theorem zero_width_energy {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (x a : Rat) :
    storage zL 0 x = 0 ∧ dissipation zL 0 x a = 0
      ∧ outFlux zL zR (stepLayer 0 x a)
        = inFlux zL a := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [storage]
    grind
  · simp only [dissipation]
    grind
  · rw [stepLayer_zero_width, outFlux_eq hL hR]
    simp only [inFlux]

/-! ## Main declarations -/

theorem evolution_linear_contraction :
    ∀ {q : Rat} (_hq : 0 ≤ q) (a b : Nat → Rat)
      (x0 y0 c : Rat) (t : Nat),
      evolve q (fun s => a s + b s) (x0 + y0) t
          = evolve q a x0 t + evolve q b y0 t
        ∧ evolve q (fun s => c * a s) (c * x0) t
          = c * evolve q a x0 t
        ∧ evolve q (fun _ => 0) 0 t = 0
        ∧ evolve q a x0 t - evolve q a y0 t
          = powR (retention q) t * (x0 - y0)
        ∧ abs (evolve q a x0 t - evolve q a y0 t)
          = powR (retention q) t * abs (x0 - y0)
        ∧ abs (evolve q a x0 t - evolve q a y0 t)
          ≤ abs (x0 - y0) := by
  intro q hq a b x0 y0 c t
  exact ⟨evolve_add a b x0 y0 t,
    evolve_scale c a x0 t,
    evolve_zero_stream t,
    evolve_sub_same_stream a x0 y0 t,
    evolve_abs_sub_same_stream hq a x0 y0 t,
    evolve_contraction_le hq a x0 y0 t⟩

theorem causality_and_bounds :
    ∀ {zL zR q : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (_hq : 0 ≤ q) (a b : Nat → Rat) (x0 M : Rat)
      (_ha : ∀ s, abs (a s) ≤ M)
      (t : Nat),
      ((∀ s, s < t → a s = b s)
          → evolve q a x0 t = evolve q b x0 t)
        ∧ ((∀ s, s ≤ t → a s = 0)
          → reflected zL zR q a 0 t = 0
            ∧ transmitted zL zR q a 0 t = 0)
        ∧ abs (evolve q a x0 t)
          ≤ powR (retention q) t * abs x0
            + (1 - powR (retention q) t) * M
        ∧ abs (reflected zL zR q a x0 t)
          ≤ powR (retention q) (t + 1) * abs x0
            + (1 - powR (retention q) (t + 1)) * M := by
  intro zL zR q hL hR hq a b x0 M ha t
  exact ⟨fun h => evolve_depends_on_past a b x0 t h,
    fun h => no_output_before_arrival a t h,
    evolve_abs_le hq a x0 M ha t,
    reflected_abs_le hL hR hq a x0 M ha t⟩

theorem energy_balance_storage_dissipation :
    ∀ {zL zR q : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (_hq : 0 ≤ q) (a : Nat → Rat) (x0 x : Rat)
      (n t : Nat),
      inFlux zL (a t)
          = outFlux zL zR (stepLayer q x (a t))
            + (storage zL q (stepLayer q x (a t))
              - storage zL q x)
            + dissipation zL q x (a t)
        ∧ 0 ≤ storage zL q x
        ∧ 0 ≤ dissipation zL q x (a t)
        ∧ sumR (fun s => inFlux zL (a s)) n
          = sumR (fun s => outFlux zL zR
                (evolve q a x0 (s + 1))) n
            + (storage zL q (evolve q a x0 n)
              - storage zL q x0)
            + sumR (fun s => dissipation zL q
                (evolve q a x0 s) (a s)) n
        ∧ sumR (fun s => outFlux zL zR
              (evolve q a x0 (s + 1))) n
          ≤ sumR (fun s => inFlux zL (a s)) n
            + storage zL q x0 := by
  intro zL zR q hL hR hq a x0 x n t
  exact ⟨energy_balance_step hL hR hq x (a t),
    storage_nonneg hL hq x,
    dissipation_nonneg hL hq x (a t),
    energy_balance_sum hL hR hq a x0 n,
    total_outFlux_le hL hR hq a x0 n⟩

theorem sharp_coefficients_derived :
    ∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (a d x0 : Rat) (s : Nat → Rat) (t : Nat),
      a + matchL zL zR a d = matchR zL zR a d + d
        ∧ (a - matchL zL zR a d) / zL
          = (matchR zL zR a d - d) / zR
        ∧ (∀ b c : Rat, a + b = c + d
            → (a - b) / zL = (c - d) / zR
            → b = matchL zL zR a d
              ∧ c = matchR zL zR a d)
        ∧ matchL zL zR a 0 = reflCoeff zL zR * a
        ∧ matchR zL zR a 0 = transCoeff zL zR * a
        ∧ reflected zL zR 0 s x0 t
          = reflCoeff zL zR * s t
        ∧ transmitted zL zR 0 s x0 t
          = transCoeff zL zR * s t
        ∧ transCoeff zL zR = 1 + reflCoeff zL zR := by
  intro zL zR hL hR a d x0 s t
  have h0 := zero_width_outputs zL zR s x0 t
  exact ⟨match_pressure hL hR a d,
    match_velocity hL hR a d,
    fun b c hp hv => match_unique hL hR a d b c hp hv,
    matchL_one_sided a,
    matchR_one_sided a,
    h0.1, h0.2, trans_eq_one_add_refl hL hR⟩

end

end LeanPool.InterfaceWidthEvolution
