/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.DensitySigmaBeat.Attainment
public import LeanPool.DensitySigmaBeat.Basic
public import LeanPool.DensitySigmaBeat.BeatTiming
public import LeanPool.DensitySigmaBeat.Evolution
public import LeanPool.DensitySigmaBeat.Falsification
public import LeanPool.DensitySigmaBeat.Midpoint
public import LeanPool.DensitySigmaBeat.Orbit

/-! Exercises for the rational midpoint scheme and the resulting beat dynamics. -/

open LeanPool.DensitySigmaBeat

challenge_pair

public theorem midpoint_step_iff_challenge :
    ∀ {p : BeatParams} (_hA : p.sigmaA ≠ 0) (_hB : p.sigmaB ≠ 0)
      (before after : BeatState),
      widthMidpoint p.sigmaA p.dt before.a after.a ∧
        widthMidpoint p.sigmaB p.dt before.b after.b ↔ after = stepState p before :=
  midpoint_step_iff

public theorem relative_evolve_rotation_challenge :
    ∀ {p : BeatParams} (_hA : 0 < p.sigmaA) (_hB : 0 < p.sigmaB)
    (s : BeatState) (t : Nat),
    relative (evolve p s t)
      = rotatePow (beatTurn p) t (relative s) := relative_evolve_rotation

public theorem relative_orbit_return_iff_challenge :
    ∀ {p : BeatParams} (_hA : 0 < p.sigmaA) (_hB : 0 < p.sigmaB)
      {s : BeatState} (_hs : relative s ≠ zeroPhasor) (n : Nat),
      relative (evolve p s n) = relative s ↔
        n = 0 ∨ beatTurn p = 0 ∨ (beatTurn p = 1 ∨ beatTurn p = -1) ∧ 4 ∣ n :=
  relative_orbit_return_iff

public theorem relative_orbit_injective_challenge :
    ∀ {p : BeatParams} (_hA : 0 < p.sigmaA) (_hB : 0 < p.sigmaB)
      {s : BeatState} (_hs : relative s ≠ zeroPhasor) (_h0 : beatTurn p ≠ 0)
      (_h1 : beatTurn p ≠ 1) (_hneg : beatTurn p ≠ -1),
      Function.Injective (fun n => relative (evolve p s n)) :=
  relative_orbit_injective

public theorem sector_power_evolve_preserved_challenge :
    ∀ (p : BeatParams) (s : BeatState) (t : Nat),
    normSq (evolve p s t).a = normSq s.a
      ∧ normSq (evolve p s t).b = normSq s.b
      ∧ normSq (relative (evolve p s t)) = normSq (relative s)
      ∧ totalPower (evolve p s t) = totalPower s := sector_power_evolve_preserved

public theorem step_invertible_challenge :
    ∀ (p : BeatParams) (s : BeatState),
    invStepState p (stepState p s) = s
      ∧ stepState p (invStepState p s) = s := step_invertible

public theorem equal_width_no_beat_challenge :
    ∀ {p : BeatParams} (_hA : 0 < p.sigmaA) (_hB : 0 < p.sigmaB)
    (_h : p.sigmaA = p.sigmaB) (s : BeatState) (t : Nat),
    beatTurn p = 0
      ∧ relative (evolve p s t) = relative s
      ∧ sumPower (evolve p s t) = sumPower s
      ∧ diffPower (evolve p s t) = diffPower s := equal_width_no_beat

public theorem beatTurn_closed_form_sign_challenge :
    ∀ {p : BeatParams} (_hA : 0 < p.sigmaA) (_hB : 0 < p.sigmaB),
    beatTurn p
        = 2 * p.dt * (p.sigmaA - p.sigmaB)
          / (4 * p.sigmaA * p.sigmaB + p.dt * p.dt)
      ∧ (0 < beatTurn p ↔ 0 < p.dt * (p.sigmaA - p.sigmaB))
      ∧ (beatTurn p < 0 ↔ p.dt * (p.sigmaA - p.sigmaB) < 0)
      ∧ (beatTurn p = 0 ↔ p.dt = 0 ∨ p.sigmaA = p.sigmaB) := beatTurn_closed_form_sign

public theorem quarter_beat_timing_challenge :
    ∀ {p : BeatParams} (_hA : 0 < p.sigmaA) (_hB : 0 < p.sigmaB)
    (_hq : beatTurn p = 1) {s : BeatState} {r : Rat}
    (_hr : 0 < r) (_hrel : relative s = ⟨r, 0⟩),
    relative (evolve p s 1) = ⟨0, r⟩
      ∧ relative (evolve p s 2) = ⟨-r, 0⟩
      ∧ antiPhase (relative (evolve p s 2))
      ∧ relative (evolve p s 4) = ⟨r, 0⟩
      ∧ ¬ antiPhase (relative (evolve p s 0))
      ∧ ¬ antiPhase (relative (evolve p s 1))
      ∧ (∀ t : Nat, relative (evolve p s (t + 4))
          = relative (evolve p s t))
      ∧ (∀ t : Nat, relative (evolve p s (t + 2))
          = negPhasor (relative (evolve p s t))) := quarter_beat_timing

public theorem sigma_design_attainment_challenge :
    ∀ {sigmaA dt q : Rat} (_hA : 0 < sigmaA) (_hdt : 0 < dt)
    (_h1 : 0 < 2 * sigmaA - q * dt)
    (_h2 : 0 < dt + 2 * q * sigmaA),
    ∃ sigmaB : Rat, 0 < sigmaB
      ∧ sigmaB = dt * (2 * sigmaA - q * dt)
          / (2 * (dt + 2 * q * sigmaA))
      ∧ beatTurn ⟨sigmaA, sigmaB, dt⟩ = q := sigma_design_attainment

public theorem beat_threshold_iff_challenge :
    ∀ {p : BeatParams} (q : Rat) (_hA : 0 < p.sigmaA)
    (_hB : 0 < p.sigmaB)
    (_hq : 0 < p.dt + 2 * q * p.sigmaA),
    q ≤ beatTurn p
      ↔ p.sigmaB ≤ p.dt * (2 * p.sigmaA - q * p.dt)
          / (2 * (p.dt + 2 * q * p.sigmaA)) := beat_threshold_iff

public theorem alignment_attainment_challenge :
    ∀ (p : BeatParams) (t : Nat) {r : Rat} (_hr : 0 < r),
    ∃ s s' : BeatState,
      relative (evolve p s t) = ⟨r, 0⟩
      ∧ inPhase (relative (evolve p s t))
      ∧ sumPower (evolve p s t) = (1 + r) * (1 + r)
      ∧ relative (evolve p s' t) = ⟨-r, 0⟩
      ∧ antiPhase (relative (evolve p s' t))
      ∧ sumPower (evolve p s' t) = (1 - r) * (1 - r) := alignment_attainment

public theorem attainment_nonunique_challenge :
    ∀ (p : BeatParams) (t : Nat) {r : Rat},
    ∃ s₁ s₂ : BeatState, s₁ ≠ s₂
      ∧ relative (evolve p s₁ t) = ⟨r, 0⟩
      ∧ relative (evolve p s₂ t) = ⟨r, 0⟩ := attainment_nonunique

public theorem attainment_iff_initial_challenge :
    ∀ {p : BeatParams} (_hA : 0 < p.sigmaA) (_hB : 0 < p.sigmaB)
    (s : BeatState) (w : Phasor) (t : Nat),
    relative (evolve p s t) = w
      ↔ relative s = rotatePow (-beatTurn p) t w := attainment_iff_initial

public theorem impulse_attainment_challenge :
    ∀ (p : BeatParams) (s : BeatState) (_hs : normSq s.a = 1)
    (w : Phasor) (t : Nat),
    ∃ delta : Phasor, delta = impulseDelta p s w t
      ∧ (evolve p ⟨s.a, addPhasor s.b delta⟩ t).b
          = mulPhasor w (rotatePow (turnA p) t s.a)
      ∧ relative (evolve p ⟨s.a, addPhasor s.b delta⟩ t) = w := impulse_attainment

public theorem interference_power_exact_bounds_challenge :
    ∀ (p : BeatParams) (s : BeatState) (t : Nat),
    sumPower (evolve p s t)
        = totalPower s + 2 * (relative (evolve p s t)).re
      ∧ diffPower (evolve p s t)
          = totalPower s - 2 * (relative (evolve p s t)).re
      ∧ (sumPower (evolve p s t) - totalPower s)
            * (sumPower (evolve p s t) - totalPower s)
          + (2 * cross (evolve p s t).a (evolve p s t).b)
            * (2 * cross (evolve p s t).a (evolve p s t).b)
          = 4 * (normSq s.a * normSq s.b)
      ∧ (sumPower (evolve p s t) - totalPower s)
            * (sumPower (evolve p s t) - totalPower s)
          ≤ 4 * (normSq s.a * normSq s.b)
      ∧ ((sumPower (evolve p s t) - totalPower s)
            * (sumPower (evolve p s t) - totalPower s)
          = 4 * (normSq s.a * normSq s.b)
        ↔ cross (evolve p s t).a (evolve p s t).b = 0) := interference_power_exact_bounds

public theorem falsification_wrong_sign_no_drift_challenge :
    ∀ {p : BeatParams} (_hA : 0 < p.sigmaA) (_hB : 0 < p.sigmaB)
    (_h : p.sigmaB < p.sigmaA) (_hdt : 0 < p.dt)
    (s : BeatState) (_hs : relative s ≠ zeroPhasor),
    0 < beatTurn p
      ∧ 0 < sinTurn (beatTurn p)
      ∧ ¬ beatTurn p ≤ 0
      ∧ 0 < cross (relative s) (relative (evolve p s 1))
      ∧ ∀ t : Nat, normSq (evolve p s t).a = normSq s.a
          ∧ normSq (evolve p s t).b = normSq s.b
          ∧ normSq (relative (evolve p s t))
              = normSq (relative s)
          ∧ totalPower (evolve p s t) = totalPower s := falsification_wrong_sign_no_drift

public theorem capstone_density_sigma_beat_challenge :
    ∀ {p : BeatParams} (_hA : 0 < p.sigmaA) (_hB : 0 < p.sigmaB)
    (_h : p.sigmaB < p.sigmaA) (_hdt : 0 < p.dt)
    (s : BeatState) (t : Nat) {r : Rat} (_hr : 0 < r),
    relative (evolve p s t)
        = rotatePow (beatTurn p) t (relative s)
      ∧ normSq (evolve p s t).a = normSq s.a
      ∧ normSq (evolve p s t).b = normSq s.b
      ∧ normSq (relative (evolve p s t)) = normSq (relative s)
      ∧ 0 < beatTurn p
      ∧ (∃ s' : BeatState, relative (evolve p s' t) = ⟨r, 0⟩
          ∧ inPhase (relative (evolve p s' t)))
      ∧ p.sigmaB ≤ p.dt * (2 * p.sigmaA - beatTurn p * p.dt)
          / (2 * (p.dt + 2 * beatTurn p * p.sigmaA))
      ∧ beatTurn ⟨2, 1 / 3, 2⟩ = 1 := capstone_density_sigma_beat
