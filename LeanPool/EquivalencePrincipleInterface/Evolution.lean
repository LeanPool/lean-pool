/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.EquivalencePrincipleInterface.Basic

/-! # Pair-fall evolution under differential acceleration

Candidate model only. Claims only what Lean proves.
No added numbers: step size, differential
acceleration, initial signed displacement, and initial relative
velocity are declared inputs.

Specified dynamics: semi-implicit (symplectic) fall
steps. At each step the relative velocity first gains
`tau * delta`, then the signed displacement gains `tau` times
the new relative velocity. This is the discrete fall
of the pair: constant differential acceleration,
exact closed forms, exact second-difference curvature
`tau^2 * delta`, and an exact modified-energy
invariant. Zero differential acceleration is exact
universality: signed displacement drifts linearly, and from
rest it never moves.
-/

namespace LeanPool.EquivalencePrincipleInterface

public section

/-- One semi-implicit fall step on the pair state
(signed displacement, relative velocity). -/
@[expose] def pairStep (tau delta : Rat) :
    Rat × Rat → Rat × Rat
  | (d, u) => (d + tau * (u + tau * delta),
      u + tau * delta)

theorem pairStep_fst (tau delta d u : Rat) :
    (pairStep tau delta (d, u)).1
      = d + tau * (u + tau * delta) := rfl

theorem pairStep_snd (tau delta d u : Rat) :
    (pairStep tau delta (d, u)).2
      = u + tau * delta := rfl

theorem pairStep_vel_add (tau delta d u : Rat) :
    (pairStep tau delta (d, u)).2 - u = tau * delta := by
  rw [pairStep_snd]
  grind

theorem pairStep_sep_add (tau delta d u : Rat) :
    (pairStep tau delta (d, u)).1 - d
      = tau * (pairStep tau delta (d, u)).2 := by
  rw [pairStep_fst, pairStep_snd]
  grind

theorem pairStep_null_delta (tau d u : Rat) :
    pairStep tau 0 (d, u) = (d + tau * u, u) := by
  unfold pairStep
  grind

theorem pairStep_rest (tau delta d : Rat) :
    pairStep tau delta (d, 0)
      = (d + tau * tau * delta, tau * delta) := by
  unfold pairStep
  grind

theorem pairStep_zero_step (delta d u : Rat) :
    pairStep 0 delta (d, u) = (d, u) := by
  unfold pairStep
  grind

/-- Inverse fall step: recover the previous state. -/
@[expose] def pairStepInv (tau delta : Rat) :
    Rat × Rat → Rat × Rat
  | (d, u) => (d - tau * u, u - tau * delta)

theorem pairStepInv_pairStep (tau delta d u : Rat) :
    pairStepInv tau delta (pairStep tau delta (d, u))
      = (d, u) := by
  unfold pairStep pairStepInv
  grind

theorem pairStep_pairStepInv (tau delta d u : Rat) :
    pairStep tau delta (pairStepInv tau delta (d, u))
      = (d, u) := by
  unfold pairStep pairStepInv
  grind

/-- Pair state after `n` fall steps from initial
signed displacement `d0` and relative velocity `u0`. -/
@[expose] def stateAt (tau delta d0 u0 : Rat) :
    Nat → Rat × Rat
  | 0 => (d0, u0)
  | n + 1 => pairStep tau delta
      (stateAt tau delta d0 u0 n)

/-- Signed displacement after `n` fall steps. -/
@[expose] def sepAt (tau delta d0 u0 : Rat) (n : Nat) :
    Rat :=
  (stateAt tau delta d0 u0 n).1

/-- Second difference of three consecutive signed relative displacements. -/
@[expose] def displacementCurvature (tau delta d0 u0 : Rat) (n : Nat) : Rat :=
  sepAt tau delta d0 u0 (n + 2) - 2 * sepAt tau delta d0 u0 (n + 1)
    + sepAt tau delta d0 u0 n

/-- Relative velocity after `n` fall steps. -/
@[expose] def velAt (tau delta d0 u0 : Rat) (n : Nat) :
    Rat :=
  (stateAt tau delta d0 u0 n).2

theorem stateAt_zero (tau delta d0 u0 : Rat) :
    stateAt tau delta d0 u0 0 = (d0, u0) := rfl

theorem stateAt_succ (tau delta d0 u0 : Rat) (n : Nat) :
    stateAt tau delta d0 u0 (n + 1)
      = pairStep tau delta
          (stateAt tau delta d0 u0 n) := rfl

theorem sepAt_zero (tau delta d0 u0 : Rat) :
    sepAt tau delta d0 u0 0 = d0 := rfl

theorem velAt_zero (tau delta d0 u0 : Rat) :
    velAt tau delta d0 u0 0 = u0 := rfl

theorem velAt_succ (tau delta d0 u0 : Rat) (n : Nat) :
    velAt tau delta d0 u0 (n + 1)
      = velAt tau delta d0 u0 n + tau * delta := by
  unfold velAt
  rw [stateAt_succ]
  cases h : stateAt tau delta d0 u0 n with
  | mk d u =>
    rw [pairStep_snd]

theorem sepAt_succ (tau delta d0 u0 : Rat) (n : Nat) :
    sepAt tau delta d0 u0 (n + 1)
      = sepAt tau delta d0 u0 n
        + tau * velAt tau delta d0 u0 (n + 1) := by
  unfold velAt sepAt
  rw [stateAt_succ]
  cases h : stateAt tau delta d0 u0 n with
  | mk d u =>
    rw [pairStep_fst, pairStep_snd]

theorem vel_step_diff (tau delta d0 u0 : Rat) (n : Nat) :
    velAt tau delta d0 u0 (n + 1)
      - velAt tau delta d0 u0 n = tau * delta := by
  rw [velAt_succ]
  grind

theorem sep_step_diff (tau delta d0 u0 : Rat) (n : Nat) :
    sepAt tau delta d0 u0 (n + 1)
      - sepAt tau delta d0 u0 n
      = tau * velAt tau delta d0 u0 (n + 1) := by
  rw [sepAt_succ]
  grind

theorem sep_second_diff (tau delta d0 u0 : Rat)
    (n : Nat) :
    displacementCurvature tau delta d0 u0 n
      = tau * tau * delta := by
  unfold displacementCurvature
  have h1 := sep_step_diff tau delta d0 u0 (n + 1)
  have h2 := sep_step_diff tau delta d0 u0 n
  have h3 := vel_step_diff tau delta d0 u0 (n + 1)
  have e1 : n + 1 + 1 = n + 2 := by omega
  rw [e1] at h1 h3
  grind

theorem sep_second_diff_pos_iff
    {tau delta d0 u0 : Rat} (htau : tau ≠ 0)
    (n : Nat) :
    0 < displacementCurvature tau delta d0 u0 n
    ↔ 0 < delta := by
  rw [sep_second_diff]
  constructor
  · intro hpos
    have h2 := pos_of_mul_pos_left
      (sq_pos_of_ne htau) hpos
    exact h2
  · intro hdelta
    exact Rat.mul_pos (sq_pos_of_ne htau) hdelta

theorem sep_second_diff_eq_zero_iff
    {tau delta d0 u0 : Rat} (htau : tau ≠ 0)
    (n : Nat) :
    displacementCurvature tau delta d0 u0 n = 0
    ↔ delta = 0 := by
  rw [sep_second_diff]
  constructor
  · intro hEq
    have h2 : tau * tau ≠ 0 := by
      intro hc
      cases Rat.mul_eq_zero.mp hc with
      | inl h3 => exact htau h3
      | inr h3 => exact htau h3
    cases Rat.mul_eq_zero.mp hEq with
    | inl h3 => exact absurd h3 h2
    | inr h3 => exact h3
  · intro hEq
    rw [hEq]
    grind

theorem velAt_closed (tau delta d0 u0 : Rat) (n : Nat) :
    velAt tau delta d0 u0 n
      = u0 + n * tau * delta := by
  induction n with
  | zero =>
    rw [velAt_zero]
    grind
  | succ k ih =>
    rw [velAt_succ, ih]
    have hcast : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [hcast]
    grind

theorem sepAt_closed (tau delta d0 u0 : Rat) (n : Nat) :
    sepAt tau delta d0 u0 n
      = d0 + n * tau * u0
        + tau * tau * delta * (n * (n + 1) / 2) := by
  induction n with
  | zero =>
    rw [sepAt_zero]
    grind
  | succ k ih =>
    rw [sepAt_succ, ih, velAt_closed]
    have hcast : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [hcast]
    grind

theorem stateAt_closed (tau delta d0 u0 : Rat)
    (n : Nat) :
    stateAt tau delta d0 u0 n
      = (d0 + n * tau * u0
          + tau * tau * delta * (n * (n + 1) / 2),
        u0 + n * tau * delta) := by
  have h1 := sepAt_closed tau delta d0 u0 n
  have h2 := velAt_closed tau delta d0 u0 n
  unfold sepAt at h1
  unfold velAt at h2
  cases h : stateAt tau delta d0 u0 n with
  | mk d u =>
    rw [h] at h1 h2
    grind

theorem sepAt_rest_closed (tau delta d0 : Rat)
    (n : Nat) :
    sepAt tau delta d0 0 n
      = d0 + tau * tau * delta * (n * (n + 1) / 2) := by
  rw [sepAt_closed]
  grind

theorem velAt_rest_closed (tau delta d0 : Rat)
    (n : Nat) :
    velAt tau delta d0 0 n = n * tau * delta := by
  rw [velAt_closed]
  grind

theorem sepAt_null_closed (tau d0 u0 : Rat) (n : Nat) :
    sepAt tau 0 d0 u0 n = d0 + n * tau * u0 := by
  rw [sepAt_closed]
  grind

theorem velAt_null_closed (tau d0 u0 : Rat) (n : Nat) :
    velAt tau 0 d0 u0 n = u0 := by
  rw [velAt_closed]
  grind

theorem sepAt_null_rest (tau d0 : Rat) (n : Nat) :
    sepAt tau 0 d0 0 n = d0 := by
  rw [sepAt_null_closed]
  grind

theorem sepAt_one (tau delta d0 u0 : Rat) :
    sepAt tau delta d0 u0 1
      = d0 + tau * u0 + tau * tau * delta := by
  rw [sepAt_closed]
  grind

theorem velAt_one (tau delta d0 u0 : Rat) :
    velAt tau delta d0 u0 1 = u0 + tau * delta := by
  rw [velAt_closed]
  grind

theorem sepAt_two (tau delta d0 u0 : Rat) :
    sepAt tau delta d0 u0 2
      = d0 + 2 * tau * u0 + 3 * tau * tau * delta := by
  rw [sepAt_closed]
  grind

theorem velAt_mono_step
    {tau delta d0 u0 : Rat} (htau : 0 < tau)
    (hdelta : 0 < delta) (n : Nat) :
    velAt tau delta d0 u0 n
      < velAt tau delta d0 u0 (n + 1) := by
  rw [velAt_succ]
  have hprod : 0 < tau * delta :=
    Rat.mul_pos htau hdelta
  grind

theorem velAt_anti_mono_step
    {tau delta d0 u0 : Rat} (htau : 0 < tau)
    (hdelta : delta < 0) (n : Nat) :
    velAt tau delta d0 u0 (n + 1)
      < velAt tau delta d0 u0 n := by
  rw [velAt_succ]
  have hprod : tau * delta < 0 :=
    mul_neg_of_pos_of_neg htau hdelta
  grind

theorem stateAt_add (tau delta d0 u0 : Rat)
    (m n : Nat) :
    stateAt tau delta d0 u0 (m + n)
      = stateAt tau delta
          (sepAt tau delta d0 u0 m)
          (velAt tau delta d0 u0 m) n := by
  induction n with
  | zero =>
    rw [stateAt_zero]
    unfold sepAt velAt
    cases h : stateAt tau delta d0 u0 m with
    | mk d u => grind
  | succ k ih =>
    have e1 : m + (k + 1) = (m + k) + 1 := by omega
    rw [e1, stateAt_succ, ih, stateAt_succ]

theorem evolution_unique
    {tau delta : Rat} {s : Nat → Rat × Rat}
    (h0 : s 0 = (d0, u0))
    (hstep : ∀ n : Nat,
      s (n + 1) = pairStep tau delta (s n))
    (n : Nat) :
    s n = stateAt tau delta d0 u0 n := by
  induction n with
  | zero =>
    rw [h0, stateAt_zero]
  | succ k ih =>
    rw [hstep k, ih, stateAt_succ]

theorem delta_of_vel_step
    {tau delta d0 u0 : Rat} (htau : tau ≠ 0)
    (n : Nat) :
    delta = (velAt tau delta d0 u0 (n + 1)
      - velAt tau delta d0 u0 n) / tau := by
  rw [vel_step_diff]
  grind

theorem delta_of_second_diff
    {tau delta d0 u0 : Rat} (htau : tau ≠ 0)
    (n : Nat) :
    delta = (displacementCurvature tau delta d0 u0 n) / (tau * tau) := by
  rw [sep_second_diff]
  grind

theorem sepAt_scale
    (tau delta d0 u0 t : Rat) (n : Nat) :
    sepAt tau (t * delta) (t * d0) (t * u0) n
      = t * sepAt tau delta d0 u0 n := by
  rw [sepAt_closed, sepAt_closed]
  grind

theorem velAt_scale
    (tau delta d0 u0 t : Rat) (n : Nat) :
    velAt tau (t * delta) (t * d0) (t * u0) n
      = t * velAt tau delta d0 u0 n := by
  rw [velAt_closed, velAt_closed]
  grind

theorem sepAt_step_scale
    (tau delta d0 u0 t : Rat) (n : Nat) :
    sepAt (t * tau) delta d0 (t * u0) n
      = d0 + t * t * (sepAt tau delta d0 u0 n - d0) := by
  rw [sepAt_closed, sepAt_closed]
  grind

/-- Modified energy of the discrete fall: kinetic
term minus potential term plus the exact step
correction. -/
@[expose] def energyAt (tau delta d0 u0 : Rat)
    (n : Nat) : Rat :=
  velAt tau delta d0 u0 n * velAt tau delta d0 u0 n
    - 2 * delta * sepAt tau delta d0 u0 n
    + n * (tau * delta) * (tau * delta)

theorem energyAt_zero (tau delta d0 u0 : Rat) :
    energyAt tau delta d0 u0 0
      = u0 * u0 - 2 * delta * d0 := by
  unfold energyAt
  rw [velAt_zero, sepAt_zero]
  grind

theorem energyAt_invariant (tau delta d0 u0 : Rat)
    (n : Nat) :
    energyAt tau delta d0 u0 n
      = u0 * u0 - 2 * delta * d0 := by
  unfold energyAt
  rw [velAt_closed, sepAt_closed]
  grind

theorem energyAt_step (tau delta d0 u0 : Rat)
    (n : Nat) :
    energyAt tau delta d0 u0 (n + 1)
      = energyAt tau delta d0 u0 n := by
  rw [energyAt_invariant, energyAt_invariant]

theorem momentum_invariant (tau delta d0 u0 : Rat)
    (n : Nat) :
    velAt tau delta d0 u0 n - n * tau * delta = u0 := by
  rw [velAt_closed]
  grind

/-! ## Main declarations: evolution -/

/-- Main: one fall step and its curvature. Velocity
gains exactly `tau * delta`, signed displacement gains exactly
`tau` times the new velocity, the second difference
of signed displacement is exactly `tau^2 * delta` with sign
exactly the differential acceleration sign, and the
step is exactly invertible. -/
theorem pair_step_curvature
    {tau delta d0 u0 : Rat} (htau : tau ≠ 0)
    (n : Nat) :
    velAt tau delta d0 u0 (n + 1)
      - velAt tau delta d0 u0 n = tau * delta
    ∧ sepAt tau delta d0 u0 (n + 1)
      - sepAt tau delta d0 u0 n
      = tau * velAt tau delta d0 u0 (n + 1)
    ∧ displacementCurvature tau delta d0 u0 n
      = tau * tau * delta
    ∧ (0 < displacementCurvature tau delta d0 u0 n
      ↔ 0 < delta)
    ∧ pairStepInv tau delta
        (pairStep tau delta (d0, u0)) = (d0, u0) := by
  refine ⟨vel_step_diff tau delta d0 u0 n,
    sep_step_diff tau delta d0 u0 n,
    sep_second_diff tau delta d0 u0 n,
    sep_second_diff_pos_iff htau n,
    pairStepInv_pairStep tau delta d0 u0⟩

/-- Main: exact closed-form pair evolution at every
step, with rest and null specializations, step
composition, and uniqueness of the specified
dynamics. -/
theorem closed_form_pair_evolution
    (tau delta d0 u0 : Rat) (n : Nat) :
    velAt tau delta d0 u0 n = u0 + n * tau * delta
    ∧ sepAt tau delta d0 u0 n
      = d0 + n * tau * u0
        + tau * tau * delta * (n * (n + 1) / 2)
    ∧ sepAt tau delta d0 0 n
      = d0 + tau * tau * delta * (n * (n + 1) / 2)
    ∧ sepAt tau 0 d0 u0 n = d0 + n * tau * u0
    ∧ sepAt tau 0 d0 0 n = d0
    ∧ (∀ m : Nat,
        stateAt tau delta d0 u0 (m + n)
          = stateAt tau delta
              (sepAt tau delta d0 u0 m)
              (velAt tau delta d0 u0 m) n) := by
  refine ⟨velAt_closed tau delta d0 u0 n,
    sepAt_closed tau delta d0 u0 n,
    sepAt_rest_closed tau delta d0 n,
    sepAt_null_closed tau d0 u0 n,
    sepAt_null_rest tau d0 n, ?_⟩
  intro m
  exact stateAt_add tau delta d0 u0 m n

/-- Main: exact invariants of the discrete fall.
Modified energy is conserved at every step and the
signed displacement second difference identifies the differential
acceleration exactly at nonzero step size. -/
theorem modified_energy_invariant
    {tau delta d0 u0 : Rat} (htau : tau ≠ 0)
    (n : Nat) :
    energyAt tau delta d0 u0 n
      = u0 * u0 - 2 * delta * d0
    ∧ energyAt tau delta d0 u0 (n + 1)
      = energyAt tau delta d0 u0 n
    ∧ velAt tau delta d0 u0 n - n * tau * delta = u0
    ∧ delta = (displacementCurvature tau delta d0 u0 n) / (tau * tau) := by
  refine ⟨energyAt_invariant tau delta d0 u0 n,
    energyAt_step tau delta d0 u0 n,
    momentum_invariant tau delta d0 u0 n,
    delta_of_second_diff htau n⟩

/-! ## Stability with a linear restoring force

The model declares the acceleration at signed displacement `d` to be
`-stiffness * d`. Each update changes the relative velocity using this
current acceleration and then drifts with the updated velocity.
-/

/-- Kick–drift update for a linear restoring acceleration, with displacement first
and velocity second. -/
@[expose] def restoringStep (tau stiffness : Rat) (state : Rat × Rat) : Rat × Rat :=
  let velocity := state.2 - tau * stiffness * state.1
  (state.1 + tau * velocity, velocity)

/-- The iterates of the restoring-force update with a fixed stiffness and step size. -/
@[expose] def restoringOrbit (tau stiffness : Rat) (initial : Rat × Rat) : Nat → Rat × Rat
  | 0 => initial
  | n + 1 => restoringStep tau stiffness (restoringOrbit tau stiffness initial n)

/-- The quadratic energy conserved exactly by the restoring kick–drift update. -/
@[expose] def restoringEnergy (tau stiffness : Rat) (state : Rat × Rat) : Rat :=
  state.2 ^ 2 + stiffness * state.1 ^ 2 - tau * stiffness * state.1 * state.2

private theorem restoringEnergy_step (tau stiffness : Rat) (state : Rat × Rat) :
    restoringEnergy tau stiffness (restoringStep tau stiffness state) =
      restoringEnergy tau stiffness state := by
  rcases state with ⟨displacement, velocity⟩
  simp only [restoringEnergy, restoringStep]
  grind

private theorem restoringEnergy_orbit (tau stiffness : Rat) (initial : Rat × Rat) (n : Nat) :
    restoringEnergy tau stiffness (restoringOrbit tau stiffness initial n) =
      restoringEnergy tau stiffness initial := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change restoringEnergy tau stiffness (restoringStep tau stiffness
      (restoringOrbit tau stiffness initial k)) = _
    rw [restoringEnergy_step, ih]

private theorem restoringEnergy_controls_state {tau stiffness : Rat}
    (hstiffness : 0 < stiffness) (state : Rat × Rat) :
    state.1 ^ 2 * (stiffness * (1 - tau * tau * stiffness / 4)) ≤
      restoringEnergy tau stiffness state ∧
    state.2 ^ 2 * (1 - tau * tau * stiffness / 4) ≤ restoringEnergy tau stiffness state := by
  rcases state with ⟨displacement, velocity⟩
  simp only [restoringEnergy]
  constructor
  · have h := sq_nonneg (velocity - tau * stiffness * displacement / 2)
    grind
  · have h := Rat.mul_nonneg (show 0 ≤ stiffness by grind)
      (sq_nonneg (displacement - tau * velocity / 2))
    grind

/-- With positive stiffness and `tau² * stiffness < 4`, the restoring-force orbit
preserves its quadratic energy and both displacement and velocity stay bounded
at every step by the initial energy and the positive stability margin. -/
theorem restoring_force_stability {tau stiffness : Rat}
    (hstiffness : 0 < stiffness) (hstep : tau * tau * stiffness < 4)
    (initial : Rat × Rat) (n : Nat) :
    restoringEnergy tau stiffness (restoringOrbit tau stiffness initial n) =
      restoringEnergy tau stiffness initial ∧
    (restoringOrbit tau stiffness initial n).1 ^ 2 ≤ restoringEnergy tau stiffness initial /
      (stiffness * (1 - tau * tau * stiffness / 4)) ∧
    (restoringOrbit tau stiffness initial n).2 ^ 2 ≤ restoringEnergy tau stiffness initial /
      (1 - tau * tau * stiffness / 4) := by
  have hf : 0 < 1 - tau * tau * stiffness / 4 := by grind
  have hweighted := Rat.mul_pos hstiffness hf
  have henergy := restoringEnergy_orbit tau stiffness initial n
  have ⟨hposition, hvelocity⟩ := restoringEnergy_controls_state (tau := tau) hstiffness
    (restoringOrbit tau stiffness initial n)
  rw [henergy] at hposition hvelocity
  refine ⟨henergy, Rat.not_lt.mp ?_, Rat.not_lt.mp ?_⟩
  · intro hlt
    exact (Rat.not_lt.mpr hposition) ((Rat.div_lt_iff hweighted).mp hlt)
  · intro hlt
    exact (Rat.not_lt.mpr hvelocity) ((Rat.div_lt_iff hf).mp hlt)
