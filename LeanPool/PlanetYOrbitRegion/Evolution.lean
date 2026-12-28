/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PlanetYOrbitRegion.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Specified evolution of a Planet Y orbit state

Candidate only. No discovery claim. Claims only
what Lean proves.

One step of the declared dynamics rotates the
orbital phase, precesses and contracts the tilt
deviation from a declared forced plane, and holds
radius and mass constant. The phase rotation is
the motion along the orbit; the tilt evolution is
the plane settling. The two are independent in the
model, which is exactly the identifiability point:
the plane readout trajectory carries no phase
information at any time.
-/

namespace LeanPool.PlanetYOrbitRegion

public section

/-- Declared dynamics parameters: forced plane,
tilt retention, tilt precession rotation, and
phase advance rotation. All declared inputs. -/
structure Params where
  /-- Target tilt of the forced plane. -/
  forced : Vec
  /-- Factor multiplying the tilt deviation after precession. -/
  retention : Rat
  /-- Cosine coefficient of the tilt precession rotation. -/
  tiltRotA : Rat
  /-- Sine coefficient of the tilt precession rotation. -/
  tiltRotB : Rat
  /-- Cosine coefficient of the orbital phase rotation. -/
  phaseRotA : Rat
  /-- Sine coefficient of the orbital phase rotation. -/
  phaseRotB : Rat

/-- Orbit state: plane tilt, unit phase along the
orbit, radius in AU, mass in Earth masses. -/
structure State where
  /-- Plane tilt in the declared tilt basis. -/
  tilt : Vec
  /-- Orbital phase vector in the orbital-plane basis. -/
  phase : Vec
  /-- Orbital radius in astronomical units. -/
  radius : Rat
  /-- Planet mass in Earth masses. -/
  mass : Rat

/-- A state in the declared Planet Y window: unit
phase, radius `100` to `200` AU, mass `0.06` to `1`
Earth masses. The window is the known record; the
phase inside it is unconstrained by that record. -/
@[expose] def Valid (s : State) : Prop :=
  normSq s.phase = 1 ∧
    radiusMin ≤ s.radius ∧ s.radius ≤ radiusMax ∧
    massMin ≤ s.mass ∧ s.mass ≤ massMax

/-- The generous readout handed to a predictor:
exact tilt, exact radius, exact mass. Phase is
the only state component withheld, because phase
is the component the warp record does not contain. -/
structure Readout where
  /-- Exact plane tilt supplied to the predictor. -/
  tilt : Vec
  /-- Exact orbital radius in astronomical units. -/
  radius : Rat
  /-- Exact planet mass in Earth masses. -/
  mass : Rat

/-- Readout of a state. -/
@[expose] def readout (s : State) : Readout :=
  ⟨s.tilt, s.radius, s.mass⟩

/-- Warp-only readout: the plane tilt alone. -/
@[expose] def warpOnly (s : State) : Vec := s.tilt

/-- Coordinate in the orbital-plane basis, AU:
radius times unit phase. -/
@[expose] def coordinate (s : State) : Vec :=
  vecScale s.radius s.phase

/-- Antipodal state: same plane, radius, and mass,
half an orbit away in phase. -/
@[expose] def antipode (s : State) : State :=
  ⟨s.tilt, vecNeg s.phase, s.radius, s.mass⟩

/-- Tilt deviation from the forced plane. -/
@[expose] def deviation (p : Params) (s : State) : Vec :=
  vecSub s.tilt p.forced

theorem state_ext {s t : State}
    (htilt : s.tilt = t.tilt)
    (hphase : s.phase = t.phase)
    (hradius : s.radius = t.radius)
    (hmass : s.mass = t.mass) : s = t := by
  cases s; cases t; simp_all

theorem readout_ext {r q : Readout}
    (htilt : r.tilt = q.tilt)
    (hradius : r.radius = q.radius)
    (hmass : r.mass = q.mass) : r = q := by
  cases r; cases q; simp_all

/-- Precess and contract the tilt deviation from the forced plane. -/
@[expose] def stepTilt (p : Params) (tilt : Vec) : Vec :=
  vecAdd p.forced
    (vecScale p.retention (rot p.tiltRotA p.tiltRotB (vecSub tilt p.forced)))

/-- One specified step: phase rotates, tilt deviation
precesses and contracts, radius and mass constant. -/
@[expose] def stepState (p : Params) (s : State) : State :=
  ⟨stepTilt p s.tilt, rot p.phaseRotA p.phaseRotB s.phase, s.radius, s.mass⟩

/-- Iterated specified evolution. -/
@[expose] def evolve (p : Params) (s : State) :
    Nat → State
  | 0 => s
  | t + 1 => stepState p (evolve p s t)

theorem evolve_zero (p : Params) (s : State) :
    evolve p s 0 = s := rfl

theorem evolve_succ (p : Params) (s : State) (t : Nat) :
    evolve p s (t + 1) = stepState p (evolve p s t) := rfl

theorem evolve_add (p : Params) (s : State)
    (m n : Nat) :
    evolve p s (m + n) = evolve p (evolve p s m) n := by
  induction n with
  | zero => simp [evolve]
  | succ n ih =>
    have h : m + (n + 1) = (m + n) + 1 := by omega
    rw [h, evolve_succ, evolve_succ, ih]

theorem stepState_radius (p : Params) (s : State) :
    (stepState p s).radius = s.radius := rfl

theorem stepState_mass (p : Params) (s : State) :
    (stepState p s).mass = s.mass := rfl

theorem stepState_phase (p : Params) (s : State) :
    (stepState p s).phase =
      rot p.phaseRotA p.phaseRotB s.phase := rfl

theorem deviation_stepState (p : Params) (s : State) :
    deviation p (stepState p s) =
      vecScale p.retention
        (rot p.tiltRotA p.tiltRotB (deviation p s)) := by
  unfold deviation stepState stepTilt
  simp only []
  rw [vecSub_add_cancel]

/-! ## Closed form -/

theorem evolve_phase (p : Params) (s : State) (t : Nat) :
    (evolve p s t).phase =
      rotPow p.phaseRotA p.phaseRotB t s.phase := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [evolve_succ, stepState_phase, ih, rotPow_succ]

theorem evolve_radius (p : Params) (s : State) (t : Nat) :
    (evolve p s t).radius = s.radius := by
  induction t with
  | zero => rfl
  | succ t ih => rw [evolve_succ, stepState_radius, ih]

theorem evolve_mass (p : Params) (s : State) (t : Nat) :
    (evolve p s t).mass = s.mass := by
  induction t with
  | zero => rfl
  | succ t ih => rw [evolve_succ, stepState_mass, ih]

theorem evolve_deviation (p : Params) (s : State)
    (t : Nat) :
    deviation p (evolve p s t) =
      vecScale (p.retention ^ t)
        (rotPow p.tiltRotA p.tiltRotB t (deviation p s)) := by
  induction t with
  | zero =>
    rw [evolve_zero, Rat.pow_zero, vecScale_one, rotPow_zero]
  | succ t ih =>
    rw [evolve_succ, deviation_stepState, ih,
      rot_scale, vecScale_scale, Rat.pow_succ,
      rotPow_succ]
    apply congrArg (fun c => vecScale c _)
    grind

/-- Main 1. Closed form of the specified evolution:
phase is the initial phase rotated `t` times, tilt
deviation is the initial deviation precessed `t`
times and scaled by `retention^t`, radius and mass
are constant. Exact solution of the declared
dynamics; no real orbit is asserted. -/
theorem evolve_closed_form :
    ∀ (p : Params) (s : State) (t : Nat),
      (evolve p s t).phase =
          rotPow p.phaseRotA p.phaseRotB t s.phase ∧
        deviation p (evolve p s t) =
          vecScale (powR p.retention t)
            (rotPow p.tiltRotA p.tiltRotB t
              (deviation p s)) ∧
        (evolve p s t).radius = s.radius ∧
        (evolve p s t).mass = s.mass := by
  intro p s t
  exact ⟨evolve_phase p s t, evolve_deviation p s t,
    evolve_radius p s t, evolve_mass p s t⟩

theorem valid_evolve {p : Params}
    (hphase : p.phaseRotA * p.phaseRotA +
      p.phaseRotB * p.phaseRotB = 1)
    {s : State} (hs : Valid s) (t : Nat) :
    Valid (evolve p s t) := by
  obtain ⟨hunit, hr1, hr2, hm1, hm2⟩ := hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [evolve_phase, normSq_rotPow hphase, hunit]
  · rw [evolve_radius]; exact hr1
  · rw [evolve_radius]; exact hr2
  · rw [evolve_mass]; exact hm1
  · rw [evolve_mass]; exact hm2

theorem normSq_coordinate {s : State} (hs : Valid s) :
    normSq (coordinate s) = s.radius * s.radius := by
  obtain ⟨hunit, -, -, -, -⟩ := hs
  unfold coordinate
  rw [normSq_scale, hunit]; grind

/-- Main 2. Coordinate under evolution: the evolved
coordinate is the radius times the phase rotated
`t` times, and for a valid state under unit phase
rotation its squared length is exactly the squared
radius at every time. The coordinate moves on the
ring; its length never names its direction. -/
theorem coordinate_evolve_and_norm :
    ∀ (p : Params)
      (_hphase : p.phaseRotA * p.phaseRotA +
        p.phaseRotB * p.phaseRotB = 1)
      (s : State) (_hs : Valid s) (t : Nat),
      coordinate (evolve p s t) =
          vecScale s.radius
            (rotPow p.phaseRotA p.phaseRotB t s.phase) ∧
        normSq (coordinate (evolve p s t)) =
          s.radius * s.radius := by
  intro p hphase s hs t
  constructor
  · unfold coordinate
    rw [evolve_radius, evolve_phase]
  · have hv := valid_evolve hphase hs t
    rw [normSq_coordinate hv, evolve_radius]

/-! ## Phase blindness of the readout trajectory -/

open scoped Function in
private theorem evolve_eq_iterate (p : Params) (s : State) (t : Nat) :
    evolve p s t = (stepState p)^[t] s := by
  induction t with
  | zero => rfl
  | succ t ih => rw [evolve_succ, Function.iterate_succ_apply', ih]

open scoped Function in
theorem evolve_tilt_eq_of_tilt_eq {p : Params}
    {s q : State} (htilt : s.tilt = q.tilt) (t : Nat) :
    (evolve p s t).tilt = (evolve p q t).tilt := by
  have hstep : Function.Semiconj State.tilt (stepState p) (stepTilt p) :=
    fun _ => rfl
  rw [evolve_eq_iterate, evolve_eq_iterate, hstep.iterate_right t s,
    hstep.iterate_right t q, htilt]

/-- Main 3. Readout trajectory is phase-blind: two
states with the same tilt, radius, and mass have
identical readouts after every number of steps,
whatever their phases. Watching the warp readout
forever adds no phase information in this model.
The tilt argument applies Mathlib's `Function.Semiconj.iterate_right`. -/
theorem readout_trajectory_phase_blind :
    ∀ (p : Params) (s q : State)
      (_htilt : s.tilt = q.tilt)
      (_hradius : s.radius = q.radius)
      (_hmass : s.mass = q.mass) (t : Nat),
      readout (evolve p s t) = readout (evolve p q t) := by
  intro p s q htilt hradius hmass t
  apply readout_ext
  · exact evolve_tilt_eq_of_tilt_eq htilt t
  · change (evolve p s t).radius = (evolve p q t).radius
    rw [evolve_radius, evolve_radius, hradius]
  · change (evolve p s t).mass = (evolve p q t).mass
    rw [evolve_mass, evolve_mass, hmass]

theorem antipode_valid {s : State} (hs : Valid s) :
    Valid (antipode s) := by
  obtain ⟨hunit, hr1, hr2, hm1, hm2⟩ := hs
  refine ⟨?_, hr1, hr2, hm1, hm2⟩
  change normSq (vecNeg s.phase) = 1
  rw [normSq_neg, hunit]

theorem readout_antipode (s : State) :
    readout (antipode s) = readout s := rfl

theorem coordinate_antipode (s : State) :
    coordinate (antipode s) = vecNeg (coordinate s) := by
  unfold coordinate antipode
  simp only []
  rw [vecScale_neg]

theorem evolve_antipode (p : Params) (s : State)
    (t : Nat) :
    evolve p (antipode s) t = antipode (evolve p s t) := by
  apply state_ext
  · change (evolve p (antipode s) t).tilt =
      (evolve p s t).tilt
    exact evolve_tilt_eq_of_tilt_eq
      (p := p) (s := antipode s) (q := s) rfl t
  · change (evolve p (antipode s) t).phase =
      vecNeg (evolve p s t).phase
    rw [evolve_phase, evolve_phase]
    change rotPow p.phaseRotA p.phaseRotB t
        (vecNeg s.phase) =
      vecNeg (rotPow p.phaseRotA p.phaseRotB t s.phase)
    rw [rotPow_neg]
  · change (evolve p (antipode s) t).radius =
      (evolve p s t).radius
    rw [evolve_radius, evolve_radius]
    rfl
  · change (evolve p (antipode s) t).mass =
      (evolve p s t).mass
    rw [evolve_mass, evolve_mass]
    rfl

/-- Main 4. Antipodal separation is preserved: a
valid state and its antipode stay valid under unit
phase rotation, keep identical readouts at every
time, keep exactly opposite coordinates, and keep
squared coordinate separation exactly four times
the squared radius. Time does not resolve the
ambiguity; it transports it. -/
theorem antipodal_separation_preserved :
    ∀ (p : Params)
      (_hphase : p.phaseRotA * p.phaseRotA +
        p.phaseRotB * p.phaseRotB = 1)
      (s : State) (_hs : Valid s) (t : Nat),
      Valid (evolve p s t) ∧
        Valid (evolve p (antipode s) t) ∧
        readout (evolve p (antipode s) t) =
          readout (evolve p s t) ∧
        coordinate (evolve p (antipode s) t) =
          vecNeg (coordinate (evolve p s t)) ∧
        distSq (coordinate (evolve p s t))
            (coordinate (evolve p (antipode s) t)) =
          4 * (s.radius * s.radius) := by
  intro p hphase s hs t
  have hv := valid_evolve hphase hs t
  have hva := valid_evolve hphase (antipode_valid hs) t
  refine ⟨hv, hva, ?_, ?_, ?_⟩
  · exact readout_trajectory_phase_blind p
      (antipode s) s rfl rfl rfl t
  · rw [evolve_antipode, coordinate_antipode]
  · rw [evolve_antipode, coordinate_antipode,
      distSq_neg_self, normSq_coordinate hv,
      evolve_radius]

/-! ## Inverse step -/

/-- Explicit inverse step, for nonzero retention and
unit rotations: un-rotate the phase, un-precess and
un-contract the tilt deviation. -/
@[expose] def invStepState (p : Params) (s : State) :
    State :=
  ⟨vecAdd p.forced
      (vecScale (1 / p.retention)
        (rotInv p.tiltRotA p.tiltRotB (deviation p s))),
    rotInv p.phaseRotA p.phaseRotB s.phase,
    s.radius, s.mass⟩

theorem deviation_invStepState (p : Params) (s : State) :
    deviation p (invStepState p s) =
      vecScale (1 / p.retention)
        (rotInv p.tiltRotA p.tiltRotB (deviation p s)) := by
  unfold deviation invStepState
  simp only []
  rw [vecSub_add_cancel]
  rfl

theorem stepState_invStepState {p : Params}
    (hr : p.retention ≠ 0)
    (htilt : p.tiltRotA * p.tiltRotA +
      p.tiltRotB * p.tiltRotB = 1)
    (hphase : p.phaseRotA * p.phaseRotA +
      p.phaseRotB * p.phaseRotB = 1)
    (s : State) :
    stepState p (invStepState p s) = s := by
  apply state_ext
  · have hdev : deviation p (stepState p
        (invStepState p s)) = deviation p s := by
      rw [deviation_stepState, deviation_invStepState,
        rot_scale, rot_rotInv htilt, vecScale_scale]
      have h1 : p.retention * (1 / p.retention) = 1 := by
        grind
      rw [h1, vecScale_one]
    unfold deviation at hdev
    have := congrArg (vecAdd p.forced) hdev
    rwa [vecAdd_sub_cancel, vecAdd_sub_cancel] at this
  · change rot p.phaseRotA p.phaseRotB
        (rotInv p.phaseRotA p.phaseRotB s.phase) =
      s.phase
    exact rot_rotInv hphase s.phase
  · rfl
  · rfl

theorem invStepState_stepState {p : Params}
    (hr : p.retention ≠ 0)
    (htilt : p.tiltRotA * p.tiltRotA +
      p.tiltRotB * p.tiltRotB = 1)
    (hphase : p.phaseRotA * p.phaseRotA +
      p.phaseRotB * p.phaseRotB = 1)
    (s : State) :
    invStepState p (stepState p s) = s := by
  apply state_ext
  · have hdev : deviation p (invStepState p
        (stepState p s)) = deviation p s := by
      rw [deviation_invStepState, deviation_stepState]
      have hrot : rotInv p.tiltRotA p.tiltRotB
          (vecScale p.retention
            (rot p.tiltRotA p.tiltRotB
              (deviation p s))) =
          vecScale p.retention (deviation p s) := by
        rw [rotInv, rot_scale]
        exact congrArg (vecScale p.retention) (rotInv_rot htilt _)
      rw [hrot, vecScale_scale]
      have h1 : (1 / p.retention) * p.retention = 1 := by
        grind
      rw [h1, vecScale_one]
    unfold deviation at hdev
    have := congrArg (vecAdd p.forced) hdev
    rwa [vecAdd_sub_cancel, vecAdd_sub_cancel] at this
  · change rotInv p.phaseRotA p.phaseRotB
        (rot p.phaseRotA p.phaseRotB s.phase) =
      s.phase
    exact rotInv_rot hphase s.phase
  · rfl
  · rfl

/-- Main 12. The specified step is invertible: for
nonzero retention and unit rotations the explicit
inverse step undoes one step and is undone by it.
Distinct phases never merge under the evolution,
so the phase ambiguity is transported, not erased. -/
theorem step_invertible :
    ∀ {p : Params} (_hr : p.retention ≠ 0)
      (_htilt : p.tiltRotA * p.tiltRotA +
        p.tiltRotB * p.tiltRotB = 1)
      (_hphase : p.phaseRotA * p.phaseRotA +
        p.phaseRotB * p.phaseRotB = 1)
      (s : State),
      stepState p (invStepState p s) = s ∧
        invStepState p (stepState p s) = s := by
  intro p hr htilt hphase s
  exact ⟨stepState_invStepState hr htilt hphase s,
    invStepState_stepState hr htilt hphase s⟩

end

end LeanPool.PlanetYOrbitRegion
