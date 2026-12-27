/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PlanetYSpinPerihelion.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Specified evolution and the three-field readout

The readout returns exact rational mass, semimajor axis, and inclination.
The state also has eccentricity, orbital and spin phases, the spin axis,
and its signed spin rate. The orbital-phase increment and spin-axis
linear map are prescribed parameters.
The evolving distance observation uses the phase at the sampled tick as its chart factor.

Distinct orbital phases remain distinct under a common step. Spin phase
uses each state's signed spin rate, so different spin phases can agree
at a later tick when the rates differ. A unit rotation makes full-state
evolution invertible.

Valid states have positive mass and semimajor axis, eccentricity in
`[0, 1)`, and a unit spin axis. The preferred window is a separate predicate.
-/

namespace LeanPool.PlanetYSpinPerihelion

public section

/-- The prescribed orbital-phase increment per tick and spin-axis linear map. -/
structure Params where
  /-- Orbital phase advance per model tick. -/
  phaseStep : Rat
  /-- Diagonal coefficient of the rational spin-axis map. -/
  axisRotA : Rat
  /-- Off-diagonal coefficient of the rational spin-axis map. -/
  axisRotB : Rat

/-- Full state: mass (Earth masses), semimajor
axis (AU), inclination (degrees), orbital phase
(chart units), eccentricity, spin axis (unit
chart vector), signed spin rate (chart units per
tick; positive prograde, negative retrograde),
spin phase. -/
structure State where
  /-- Mass in Earth masses. -/
  mass : Rat
  /-- Semimajor axis in astronomical units. -/
  semi : Rat
  /-- Inclination in degrees. -/
  incl : Rat
  /-- Orbital phase in the model's chart units. -/
  phase : Rat
  /-- Orbital eccentricity. -/
  ecc : Rat
  /-- Spin axis in the two-coordinate chart. -/
  spinAxis : Vec
  /-- Signed spin rate in chart units per tick. -/
  spinRate : Rat
  /-- Spin phase in chart units. -/
  spinPhase : Rat

/-- Generous validity: positive mass and
semimajor axis, eccentricity in [0, 1), unit spin
axis. No window restriction: the record leaves
parameters outside the preferred window possible
and does not rule out a Pluto-mass perturber. -/
@[expose] def Valid (s : State) : Prop :=
  0 < s.mass ∧ 0 < s.semi ∧ 0 ≤ s.ecc ∧ s.ecc < 1 ∧
    normSq s.spinAxis = 1

/-- The preferred perturber window of the record:
mass 0.06 to 1 Earth masses, semimajor axis 100
to 200 AU, inclination at least 10 degrees.
Preferred, not exhaustive. -/
@[expose] def InWindow (s : State) : Prop :=
  massMin ≤ s.mass ∧ s.mass ≤ massMax ∧
    semiMin ≤ s.semi ∧ s.semi ≤ semiMax ∧
    inclMin ≤ s.incl

/-- The model readout gives exact mass, semimajor axis, and inclination. -/
structure Readout where
  /-- Observed mass in Earth masses. -/
  mass : Rat
  /-- Observed semimajor axis in astronomical units. -/
  semi : Rat
  /-- Observed inclination in degrees. -/
  incl : Rat

/-- Readout of a state. -/
@[expose] def readout (s : State) : Readout :=
  ⟨s.mass, s.semi, s.incl⟩

/-- Perihelion of a state. -/
@[expose] def statePeri (s : State) : Rat :=
  perihelion s.semi s.ecc

/-- Aphelion of a state. -/
@[expose] def stateAphe (s : State) : Rat :=
  aphelion s.semi s.ecc

theorem state_ext {s t : State}
    (hm : s.mass = t.mass) (ha : s.semi = t.semi)
    (hi : s.incl = t.incl) (hp : s.phase = t.phase)
    (he : s.ecc = t.ecc)
    (hx : s.spinAxis = t.spinAxis)
    (hr : s.spinRate = t.spinRate)
    (hs : s.spinPhase = t.spinPhase) : s = t := by
  cases s; cases t; simp_all

theorem readout_ext {r q : Readout}
    (hm : r.mass = q.mass) (ha : r.semi = q.semi)
    (hi : r.incl = q.incl) : r = q := by
  cases r; cases q; simp_all

theorem readout_eq_iff {s t : State} :
    readout s = readout t ↔
      s.mass = t.mass ∧ s.semi = t.semi ∧
        s.incl = t.incl := by
  constructor
  · intro h
    exact ⟨congrArg Readout.mass h,
      congrArg Readout.semi h,
      congrArg Readout.incl h⟩
  · intro h
    obtain ⟨hm, ha, hi⟩ := h
    apply readout_ext <;> simp [readout, hm, ha, hi]

/-! ## State updates: the withheld alternatives

Each update changes exactly one withheld field
and nothing the readout sees. These are the
alternative states behind every obstruction. -/

/-- Same state, different eccentricity. -/
@[expose] def withEcc (s : State) (e : Rat) :
    State :=
  { s with ecc := e }

/-- Same state, different spin axis. -/
@[expose] def withAxis (s : State) (u : Vec) :
    State :=
  { s with spinAxis := u }

/-- Same state, different signed spin rate. -/
@[expose] def withRate (s : State) (r : Rat) :
    State :=
  { s with spinRate := r }

/-- Same state, different orbital phase. -/
@[expose] def withPhase (s : State) (p : Rat) :
    State :=
  { s with phase := p }

/-- Same state, with the spin-axis vector negated. -/
@[expose] def antipodeAxis (s : State) : State :=
  withAxis s (vecNeg s.spinAxis)

theorem readout_withEcc (s : State) (e : Rat) :
    readout (withEcc s e) = readout s := rfl

theorem readout_withAxis (s : State) (u : Vec) :
    readout (withAxis s u) = readout s := rfl

theorem readout_withRate (s : State) (r : Rat) :
    readout (withRate s r) = readout s := rfl

theorem readout_withPhase (s : State) (p : Rat) :
    readout (withPhase s p) = readout s := rfl

theorem readout_antipodeAxis (s : State) :
    readout (antipodeAxis s) = readout s := rfl

theorem valid_withEcc {s : State} (hs : Valid s)
    {e : Rat} (h0 : 0 ≤ e) (h1 : e < 1) :
    Valid (withEcc s e) := by
  obtain ⟨hm, ha, -, -, hx⟩ := hs
  exact ⟨hm, ha, h0, h1, hx⟩

theorem valid_withAxis {s : State} (hs : Valid s)
    {u : Vec} (hu : normSq u = 1) :
    Valid (withAxis s u) := by
  obtain ⟨hm, ha, he0, he1, -⟩ := hs
  exact ⟨hm, ha, he0, he1, hu⟩

theorem valid_withRate {s : State} (hs : Valid s)
    (r : Rat) : Valid (withRate s r) := hs

theorem valid_withPhase {s : State} (hs : Valid s)
    (p : Rat) : Valid (withPhase s p) := hs

theorem valid_antipodeAxis {s : State}
    (hs : Valid s) : Valid (antipodeAxis s) := by
  obtain ⟨hm, ha, he0, he1, hx⟩ := hs
  refine ⟨hm, ha, he0, he1, ?_⟩
  change normSq (vecNeg s.spinAxis) = 1
  rw [normSq_neg]; exact hx

theorem inWindow_withEcc {s : State}
    (hs : InWindow s) (e : Rat) :
    InWindow (withEcc s e) := hs

theorem inWindow_withAxis {s : State}
    (hs : InWindow s) (u : Vec) :
    InWindow (withAxis s u) := hs

theorem inWindow_withRate {s : State}
    (hs : InWindow s) (r : Rat) :
    InWindow (withRate s r) := hs

theorem statePeri_withEcc (s : State) (e : Rat) :
    statePeri (withEcc s e) =
      perihelion s.semi e := rfl

theorem spinAxis_antipodeAxis (s : State) :
    (antipodeAxis s).spinAxis =
      vecNeg s.spinAxis := rfl

theorem spinRate_withRate (s : State) (r : Rat) :
    (withRate s r).spinRate = r := rfl

theorem ecc_withEcc (s : State) (e : Rat) :
    (withEcc s e).ecc = e := rfl

/-! ## The specified step and its iteration -/

/-- One specified step: phase advances by the
declared mean-motion step, spin phase advances by
the signed spin rate, spin axis precesses by the
declared linear map, with all other fields constant. -/
@[expose] def stepState (p : Params) (s : State) :
    State :=
  { s with
    phase := s.phase + p.phaseStep
    spinAxis := rot p.axisRotA p.axisRotB s.spinAxis
    spinPhase := s.spinPhase + s.spinRate }

/-- Evolution for `t` ticks, by recursion. -/
@[expose] def evolve (p : Params) (s : State) :
    Nat → State
  | 0 => s
  | t + 1 => stepState p (evolve p s t)

theorem evolve_zero (p : Params) (s : State) :
    evolve p s 0 = s := rfl

theorem evolve_succ (p : Params) (s : State)
    (t : Nat) :
    evolve p s (t + 1) =
      stepState p (evolve p s t) := rfl

theorem evolve_add (p : Params) (s : State)
    (t u : Nat) :
    evolve p s (t + u) = evolve p (evolve p s t) u := by
  induction u with
  | zero => simp [evolve_zero]
  | succ u ih =>
    have h : t + (u + 1) = (t + u) + 1 := by omega
    rw [h, evolve_succ, evolve_succ, ih]

theorem stepState_mass (p : Params) (s : State) :
    (stepState p s).mass = s.mass := rfl

theorem stepState_semi (p : Params) (s : State) :
    (stepState p s).semi = s.semi := rfl

theorem stepState_incl (p : Params) (s : State) :
    (stepState p s).incl = s.incl := rfl

theorem stepState_ecc (p : Params) (s : State) :
    (stepState p s).ecc = s.ecc := rfl

theorem stepState_spinRate (p : Params)
    (s : State) :
    (stepState p s).spinRate = s.spinRate := rfl

theorem stepState_phase (p : Params) (s : State) :
    (stepState p s).phase =
      s.phase + p.phaseStep := rfl

theorem stepState_spinPhase (p : Params)
    (s : State) :
    (stepState p s).spinPhase =
      s.spinPhase + s.spinRate := rfl

theorem stepState_spinAxis (p : Params)
    (s : State) :
    (stepState p s).spinAxis =
      rot p.axisRotA p.axisRotB s.spinAxis := rfl

theorem readout_stepState (p : Params)
    (s : State) :
    readout (stepState p s) = readout s := rfl

theorem evolve_mass (p : Params) (s : State)
    (t : Nat) : (evolve p s t).mass = s.mass := by
  induction t with
  | zero => rfl
  | succ t ih => rw [evolve_succ, stepState_mass, ih]

theorem evolve_semi (p : Params) (s : State)
    (t : Nat) : (evolve p s t).semi = s.semi := by
  induction t with
  | zero => rfl
  | succ t ih => rw [evolve_succ, stepState_semi, ih]

theorem evolve_incl (p : Params) (s : State)
    (t : Nat) : (evolve p s t).incl = s.incl := by
  induction t with
  | zero => rfl
  | succ t ih => rw [evolve_succ, stepState_incl, ih]

theorem evolve_ecc (p : Params) (s : State)
    (t : Nat) : (evolve p s t).ecc = s.ecc := by
  induction t with
  | zero => rfl
  | succ t ih => rw [evolve_succ, stepState_ecc, ih]

theorem evolve_spinRate (p : Params) (s : State)
    (t : Nat) :
    (evolve p s t).spinRate = s.spinRate := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [evolve_succ, stepState_spinRate, ih]

theorem evolve_phase (p : Params) (s : State)
    (t : Nat) :
    (evolve p s t).phase =
      s.phase + t * p.phaseStep := by
  induction t with
  | zero => simp only [evolve_zero]; grind
  | succ t ih =>
    rw [evolve_succ, stepState_phase, ih]
    have h : ((t + 1 : Nat) : Rat) =
        (t : Rat) + 1 := by
      simp
    rw [h]; grind

theorem evolve_spinPhase (p : Params) (s : State)
    (t : Nat) :
    (evolve p s t).spinPhase =
      s.spinPhase + t * s.spinRate := by
  induction t with
  | zero => simp only [evolve_zero]; grind
  | succ t ih =>
    rw [evolve_succ, stepState_spinPhase, ih,
      evolve_spinRate]
    have h : ((t + 1 : Nat) : Rat) =
        (t : Rat) + 1 := by
      simp
    rw [h]; grind

theorem evolve_spinAxis (p : Params) (s : State)
    (t : Nat) :
    (evolve p s t).spinAxis =
      rotPow p.axisRotA p.axisRotB t s.spinAxis := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [evolve_succ, stepState_spinAxis, ih,
      rotPow_succ]

private theorem evolve_eq_iterate (p : Params) (s : State) (t : Nat) :
    evolve p s t = (stepState p)^[t] s := by
  induction t with
  | zero => rfl
  | succ t ih => rw [evolve_succ, ih, Function.iterate_succ_apply']

theorem readout_evolve (p : Params) (s : State)
    (t : Nat) :
    readout (evolve p s t) = readout s := by
  rw [evolve_eq_iterate]
  have h : readout ∘ stepState p = readout := funext (readout_stepState p)
  exact congrFun (Function.iterate_invariant h t) s

theorem valid_evolve {p : Params}
    (hunit : p.axisRotA * p.axisRotA +
      p.axisRotB * p.axisRotB = 1)
    {s : State} (hs : Valid s) (t : Nat) :
    Valid (evolve p s t) := by
  obtain ⟨hm, ha, he0, he1, hx⟩ := hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [evolve_mass]; exact hm
  · rw [evolve_semi]; exact ha
  · rw [evolve_ecc]; exact he0
  · rw [evolve_ecc]; exact he1
  · rw [evolve_spinAxis, normSq_rotPow hunit, hx]

theorem inWindow_evolve (p : Params) {s : State}
    (hs : InWindow s) (t : Nat) :
    InWindow (evolve p s t) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [evolve_mass, evolve_semi, evolve_incl] <;>
    assumption

theorem statePeri_evolve (p : Params) (s : State)
    (t : Nat) :
    statePeri (evolve p s t) = statePeri s := by
  unfold statePeri
  rw [evolve_semi, evolve_ecc]

/-- Main 1. Closed form of the specified
evolution: orbital phase advances linearly by the
declared step, spin phase advances linearly by the signed
spin rate, the axis follows the iterated linear map, and
mass, semimajor axis, inclination, eccentricity,
and spin rate are invariant. Exact solution of
the declared dynamics; no real orbit or spin is
asserted. -/
theorem evolve_closed_form :
    ∀ (p : Params) (s : State) (t : Nat),
      (evolve p s t).phase =
          s.phase + t * p.phaseStep ∧
        (evolve p s t).spinPhase =
          s.spinPhase + t * s.spinRate ∧
        (evolve p s t).spinAxis =
          rotPow p.axisRotA p.axisRotB t s.spinAxis ∧
        (evolve p s t).mass = s.mass ∧
        (evolve p s t).semi = s.semi ∧
        (evolve p s t).incl = s.incl ∧
        (evolve p s t).ecc = s.ecc ∧
        (evolve p s t).spinRate = s.spinRate := by
  intro p s t
  exact ⟨evolve_phase p s t, evolve_spinPhase p s t,
    evolve_spinAxis p s t, evolve_mass p s t,
    evolve_semi p s t, evolve_incl p s t,
    evolve_ecc p s t, evolve_spinRate p s t⟩

/-! ## Invertibility and preserved distinctions -/

/-- The explicit inverse step: phase and spin
phase retreat. The transpose undoes the axis update for unit coefficients. -/
@[expose] def invStepState (p : Params)
    (s : State) : State :=
  { s with
    phase := s.phase - p.phaseStep
    spinAxis :=
      rotInv p.axisRotA p.axisRotB s.spinAxis
    spinPhase := s.spinPhase - s.spinRate }

theorem stepState_invStepState {p : Params}
    (hunit : p.axisRotA * p.axisRotA +
      p.axisRotB * p.axisRotB = 1)
    (s : State) :
    stepState p (invStepState p s) = s := by
  apply state_ext <;>
    simp [stepState, invStepState]
  grind [rot_rotInv hunit s.spinAxis]

theorem invStepState_stepState {p : Params}
    (hunit : p.axisRotA * p.axisRotA +
      p.axisRotB * p.axisRotB = 1)
    (s : State) :
    invStepState p (stepState p s) = s := by
  apply state_ext <;>
    simp [stepState, invStepState]
  grind [rotInv_rot hunit s.spinAxis]

theorem evolve_injective {p : Params}
    (hunit : p.axisRotA * p.axisRotA +
      p.axisRotB * p.axisRotB = 1)
    {s t : State} (u : Nat)
    (h : evolve p s u = evolve p t u) : s = t := by
  induction u with
  | zero => exact h
  | succ u ih =>
    apply ih
    have h1 : invStepState p (evolve p s (u + 1)) =
        evolve p s u := by
      rw [evolve_succ, invStepState_stepState hunit]
    have h2 : invStepState p (evolve p t (u + 1)) =
        evolve p t u := by
      rw [evolve_succ, invStepState_stepState hunit]
    rw [← h1, ← h2, h]

/-- The explicit inverse undoes each unit-rotation step and makes
full-state evolution injective. Distinct orbital phases and distinct
spin rates stay distinct. Spin phase advances at each state's own rate,
so its value can coincide for states with different rates. -/
theorem step_invertible_phases_never_merge :
    ∀ (p : Params)
      (_hunit : p.axisRotA * p.axisRotA +
        p.axisRotB * p.axisRotB = 1)
      (s t : State) (u : Nat),
      stepState p (invStepState p s) = s ∧
        invStepState p (stepState p s) = s ∧
        (evolve p s u = evolve p t u → s = t) ∧
        (s.phase ≠ t.phase →
          (evolve p s u).phase ≠
            (evolve p t u).phase) ∧
        (s.spinRate ≠ t.spinRate →
          (evolve p s u).spinRate ≠
            (evolve p t u).spinRate) := by
  intro p hunit s t u
  refine ⟨stepState_invStepState hunit s,
    invStepState_stepState hunit s,
    fun h => evolve_injective hunit u h, ?_, ?_⟩
  · intro hne heq
    apply hne
    rw [evolve_phase, evolve_phase] at heq
    grind
  · intro hne heq
    apply hne
    rw [evolve_spinRate, evolve_spinRate] at heq
    exact heq

/-! ## Readout blindness at every time -/

/-- Main 3. The readout trajectory is blind to
every withheld field at every time: states with
the same mass, semimajor axis, and inclination
have identical readouts after every number of
steps, whatever their eccentricity, perihelion,
orbital phase, spin axis, signed spin rate, or
spin phase. All later model readouts equal the initial one. -/
theorem readout_trajectory_blind :
    ∀ (p : Params) (s t : State)
      (_hm : s.mass = t.mass)
      (_ha : s.semi = t.semi)
      (_hi : s.incl = t.incl) (u : Nat),
      readout (evolve p s u) =
        readout (evolve p t u) := by
  intro p s t hm ha hi u
  rw [readout_evolve, readout_evolve]
  exact readout_eq_iff.mpr ⟨hm, ha, hi⟩

theorem readout_trajectory_withEcc (p : Params)
    (s : State) (e : Rat) (u : Nat) :
    readout (evolve p (withEcc s e) u) =
      readout (evolve p s u) :=
  readout_trajectory_blind p (withEcc s e) s rfl rfl rfl u

theorem readout_trajectory_withAxis (p : Params)
    (s : State) (v : Vec) (u : Nat) :
    readout (evolve p (withAxis s v) u) =
      readout (evolve p s u) :=
  readout_trajectory_blind p (withAxis s v) s rfl rfl rfl u

theorem readout_trajectory_withRate (p : Params)
    (s : State) (r : Rat) (u : Nat) :
    readout (evolve p (withRate s r) u) =
      readout (evolve p s u) :=
  readout_trajectory_blind p (withRate s r) s rfl rfl rfl u

theorem readout_trajectory_antipodeAxis
    (p : Params) (s : State) (u : Nat) :
    readout (evolve p (antipodeAxis s) u) =
      readout (evolve p s u) :=
  readout_trajectory_blind p (antipodeAxis s) s rfl rfl rfl u

/-! ## Kepler: what the semimajor axis does fix

In the declared normalized units (gravitational
parameter one, a unit choice, not data), period
squared is semimajor axis cubed and mean motion
squared is its reciprocal. Both are functions of
the semimajor axis alone, which the generous
readout hands over exactly, and over the
preferred window the period squared is bracketed
by the derived endpoint cubes. This is the one
rotation-adjacent quantity the record constrains:
how fast the planet goes around on average, not
how fast it spins and not how fast it moves
right now. -/

/-- Main 4. Kepler in declared normalized units:
period squared equals semimajor axis cubed, mean
motion squared is its reciprocal and their product
is one, both are determined by the semimajor axis
alone (states with the same semimajor axis agree
on both, whatever their eccentricity, phase, spin
axis, or spin rate), and over the preferred
window 100 to 200 AU the period squared lies
between the derived bounds 100^3 and 200^3. The
normalization is a unit choice, not data; no
period in years is asserted. -/
theorem kepler_period_and_mean_motion_window :
    ∀ (s t : State) (_hwin : InWindow s)
      (_ha : s.semi = t.semi),
      periodSq s.semi = s.semi * s.semi * s.semi ∧
        meanMotionSq s.semi * periodSq s.semi = 1 ∧
        periodSq s.semi = periodSq t.semi ∧
        meanMotionSq s.semi = meanMotionSq t.semi ∧
        100 * 100 * 100 ≤ periodSq s.semi ∧
        periodSq s.semi ≤ 200 * 200 * 200 := by
  intro s t hwin ha
  obtain ⟨-, -, h1, h2, -⟩ := hwin
  have ha_pos := lt_of_lt_of_le semiMin_pos h1
  have hwin' := periodSq_window h1 h2
  refine ⟨rfl, meanMotionSq_mul_periodSq (by grind),
    ?_, ?_, hwin'.1, hwin'.2⟩ <;> rw [ha]

theorem periodSq_evolve (p : Params) (s : State)
    (t : Nat) :
    periodSq (evolve p s t).semi =
      periodSq s.semi := by
  rw [evolve_semi]

theorem meanMotionSq_evolve (p : Params)
    (s : State) (t : Nat) :
    meanMotionSq (evolve p s t).semi =
      meanMotionSq s.semi := by
  rw [evolve_semi]

end

end LeanPool.PlanetYSpinPerihelion
