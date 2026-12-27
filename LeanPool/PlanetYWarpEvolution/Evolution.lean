/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PlanetYWarpEvolution.Basic

/-!
# Planet Y warp evolution: closed form of the dynamics

Candidate only. No discovery claim. Claims only what
Lean proves.

The specified step of `Basic` is iterated here and
solved exactly. The deviation from the forced plane
after `t` steps is the initial deviation precessed
`t` times and scaled by `retention ^ t`; the
significance accumulator gains `t` batch gains; the
sample grows by `t` batches. From the closed form:
squared distance to the forced plane scales by
`(retention ^ 2) ^ t` when the declared precession
is a chart isometry; the forced plane itself is an
exact solution; the step is invertible with an
explicit inverse when retention is nonzero; and a
strict retention factor contracts the distance
strictly at every step without ever reaching zero in
finite time. That last point is the dynamical fence
behind the attainment module: approach is not
arrival.

Declared inputs only: retention, precession, forced
plane, batch gain, and batch size are assumptions of
the model. No perturber and no warp is derived.
-/

namespace LeanPool.PlanetYWarpEvolution

public section

/-! ## One step, read off -/

theorem deviation_step (p : WarpParams) (s : WarpState) :
    deviation p (stepState p s) =
      tiltScale p.retention
        (rot p.rotA p.rotB (deviation p s)) := by
  unfold deviation stepState
  simp only []
  rw [tiltSub_add_cancel]
  rfl

theorem deltaLogL_step (p : WarpParams) (s : WarpState) :
    (stepState p s).deltaLogL =
      s.deltaLogL + p.batchGain := rfl

theorem sample_step (p : WarpParams) (s : WarpState) :
    (stepState p s).sample = s.sample + p.batchSize := rfl

theorem tilt_step (p : WarpParams) (s : WarpState) :
    (stepState p s).tilt = tiltAdd p.forced
      (tiltScale p.retention
        (rot p.rotA p.rotB (deviation p s))) := rfl

/-! ## Closed form of the iterated evolution -/

/-- Deviation closed form: after `t` steps the
deviation is the initial deviation precessed `t`
times and scaled by `retention ^ t`. Induction on
`t`; the step case is `deviation_step` plus
commutation of scaling with precession. -/
theorem deviation_evolve (p : WarpParams) (s : WarpState)
    (t : Nat) :
    deviation p (evolve p s t) =
      tiltScale (powR p.retention t)
        (rotPow p.rotA p.rotB t (deviation p s)) := by
  induction t with
  | zero =>
    rw [evolve_zero, powR_zero, rotPow_zero, tiltScale_one]
  | succ t ih =>
    rw [evolve_succ, deviation_step, ih, rotPow_succ,
      rot_scale, tiltScale_scale, powR_succ]
    congr 1
    grind

/-- Significance closed form: `t` steps add `t` batch
gains, exactly, whatever the tilt does. Sample growth
and tilt relaxation are decoupled in the specified
dynamics, and the theorem says so. -/
theorem deltaLogL_evolve (p : WarpParams) (s : WarpState)
    (t : Nat) :
    (evolve p s t).deltaLogL =
      s.deltaLogL + (t : Rat) * p.batchGain := by
  induction t with
  | zero => simp [evolve]; grind
  | succ t ih =>
    rw [evolve_succ, deltaLogL_step, ih]
    have hcast : ((t + 1 : Nat) : Rat) = (t : Rat) + 1 := by
      simp
    rw [hcast]; grind

/-- Sample closed form: `t` steps add `t` batches. -/
theorem sample_evolve (p : WarpParams) (s : WarpState)
    (t : Nat) :
    (evolve p s t).sample = s.sample + t * p.batchSize := by
  induction t with
  | zero => simp [evolve]
  | succ t ih =>
    rw [evolve_succ, sample_step, ih]
    have hmul : (t + 1) * p.batchSize =
        t * p.batchSize + p.batchSize := by
      simp [Nat.add_mul]
    omega

/-- Tilt closed form: forced plane plus the evolved
deviation. -/
theorem tilt_evolve (p : WarpParams) (s : WarpState)
    (t : Nat) :
    (evolve p s t).tilt = tiltAdd p.forced
      (tiltScale (powR p.retention t)
        (rotPow p.rotA p.rotB t (deviation p s))) := by
  have h := deviation_evolve p s t
  unfold deviation at h
  have h2 : (evolve p s t).tilt =
      tiltAdd p.forced (tiltSub (evolve p s t).tilt
        p.forced) :=
    (tiltAdd_sub_cancel _ _).symm
  rw [h2, h]
  rfl

/-- **Main 1: closed form of the evolution.** After
`t` specified steps, the deviation is the initial
deviation precessed `t` times and scaled by
`retention ^ t`, the accumulator has gained `t` batch
gains, and the sample has grown by `t` batches. This
is the exact solution of the declared dynamics; it
asserts nothing about any real Kuiper belt plane. -/
theorem evolve_closed_form (p : WarpParams) (s : WarpState)
    (t : Nat) :
    deviation p (evolve p s t) =
        tiltScale (powR p.retention t)
          (rotPow p.rotA p.rotB t (deviation p s)) ∧
      (evolve p s t).deltaLogL =
        s.deltaLogL + (t : Rat) * p.batchGain ∧
      (evolve p s t).sample =
        s.sample + t * p.batchSize :=
  ⟨deviation_evolve p s t, deltaLogL_evolve p s t,
    sample_evolve p s t⟩

/-! ## Distance to the forced plane -/

theorem distSq_step_unit {p : WarpParams}
    (hunit : p.rotA * p.rotA + p.rotB * p.rotB = 1)
    (s : WarpState) :
    distSq (stepState p s).tilt p.forced =
      (p.retention * p.retention) *
        distSq s.tilt p.forced := by
  show normSq (deviation p (stepState p s)) =
    (p.retention * p.retention) * normSq (deviation p s)
  rw [deviation_step, normSq_scale, normSq_rot_unit hunit]

/-- Squared distance to the forced plane after `t`
steps, for unit precession. -/
theorem distSq_evolve_unit {p : WarpParams}
    (hunit : p.rotA * p.rotA + p.rotB * p.rotB = 1)
    (s : WarpState) (t : Nat) :
    distSq (evolve p s t).tilt p.forced =
      powR (p.retention * p.retention) t *
        distSq s.tilt p.forced := by
  show normSq (deviation p (evolve p s t)) =
    powR (p.retention * p.retention) t *
      normSq (deviation p s)
  rw [deviation_evolve, normSq_scale,
    normSq_rotPow_unit hunit, powR_sq]

/-- **Main 2: distance scaling.** With unit
precession, squared chart distance to the forced
plane scales by exactly `(retention ^ 2) ^ t` over
`t` steps, for every initial state. Precession moves
the deviation around the forced plane; only
retention shrinks it. -/
theorem distance_to_forced_scales {p : WarpParams}
    (hunit : p.rotA * p.rotA + p.rotB * p.rotB = 1)
    (s : WarpState) (t : Nat) :
    distSq (evolve p s t).tilt p.forced =
        powR (p.retention * p.retention) t *
          distSq s.tilt p.forced ∧
      distSq (evolve p s t).tilt p.forced =
        (powR p.retention t * powR p.retention t) *
          distSq s.tilt p.forced := by
  constructor
  · exact distSq_evolve_unit hunit s t
  · rw [distSq_evolve_unit hunit s t, powR_sq]

/-- Distance never grows when retention lies in
`[0, 1]` and precession is unit. -/
theorem distSq_evolve_le {p : WarpParams}
    (hunit : p.rotA * p.rotA + p.rotB * p.rotB = 1)
    (hr0 : 0 ≤ p.retention) (hr1 : p.retention ≤ 1)
    (s : WarpState) (t : Nat) :
    distSq (evolve p s t).tilt p.forced ≤
      distSq s.tilt p.forced := by
  rw [distSq_evolve_unit hunit s t]
  have hpow : powR (p.retention * p.retention) t ≤ 1 := by
    apply powR_le_one (sq_nonneg _)
    have h := Rat.mul_le_mul_of_nonneg_left hr1 hr0
    grind
  have hnn := distSq_nonneg s.tilt p.forced
  have hmul := Rat.mul_le_mul_of_nonneg_right hpow hnn
  grind

/-- Distance stays positive at every finite time when
it starts positive and retention is nonzero: the
evolution approaches the forced plane without
arriving. -/
theorem distSq_evolve_pos {p : WarpParams}
    (hunit : p.rotA * p.rotA + p.rotB * p.rotB = 1)
    (hr : p.retention ≠ 0)
    {s : WarpState} (hs : s.tilt ≠ p.forced) (t : Nat) :
    0 < distSq (evolve p s t).tilt p.forced := by
  rw [distSq_evolve_unit hunit s t]
  apply Rat.mul_pos
  · exact powR_pos (sq_pos_of_ne hr) t
  · have hnn := distSq_nonneg s.tilt p.forced
    by_cases hpos : 0 < distSq s.tilt p.forced
    · exact hpos
    · have h0 : distSq s.tilt p.forced = 0 := by grind
      exact absurd (distSq_eq_zero_iff.mp h0) hs

/-! ## The forced plane is an exact solution -/

theorem deviation_eq_zero_of_tilt_eq_forced
    {p : WarpParams} {s : WarpState}
    (hs : s.tilt = p.forced) :
    deviation p s = tiltZero := by
  unfold deviation; rw [hs]; exact tiltSub_self _

theorem tilt_eq_forced_of_deviation_eq_zero
    {p : WarpParams} {s : WarpState}
    (hs : deviation p s = tiltZero) :
    s.tilt = p.forced := by
  unfold deviation at hs
  have hx : s.tilt.x - p.forced.x = 0 := by
    have h := congrArg Tilt.x hs
    simpa [tiltSub, tiltZero] using h
  have hy : s.tilt.y - p.forced.y = 0 := by
    have h := congrArg Tilt.y hs
    simpa [tiltSub, tiltZero] using h
  apply tilt_ext <;> grind

theorem tiltScale_tiltZero (c : Rat) :
    tiltScale c tiltZero = tiltZero := by
  apply tilt_ext <;> simp [tiltScale, tiltZero] <;> grind

/-- **Main 3: forced-plane exact solution.** A state
starting on the forced plane stays on it at every
step, while its accumulator and sample evolve by the
closed forms. Attainment of the forced plane by
starting there is exact and permanent; the
attainment module shows it is also, for nonzero
retention, the only finite-time route. -/
theorem forced_plane_exact_solution {p : WarpParams}
    {s : WarpState} (hs : s.tilt = p.forced) (t : Nat) :
    (evolve p s t).tilt = p.forced ∧
      (evolve p s t).deltaLogL =
        s.deltaLogL + (t : Rat) * p.batchGain ∧
      (evolve p s t).sample =
        s.sample + t * p.batchSize := by
  refine ⟨?_, deltaLogL_evolve p s t,
    sample_evolve p s t⟩
  rw [tilt_evolve,
    deviation_eq_zero_of_tilt_eq_forced hs,
    rotPow_zero_tilt, tiltScale_tiltZero, tiltAdd_zero]

theorem step_tilt_eq_forced {p : WarpParams}
    {s : WarpState} (hs : s.tilt = p.forced) :
    (stepState p s).tilt = p.forced := by
  have h := forced_plane_exact_solution hs 1
  rw [evolve_one] at h
  exact h.1

/-! ## Invertibility of the step -/

/-- Explicit inverse step: un-contract and
un-precess the deviation, remove one batch gain, and
remove one batch from the sample (natural
subtraction, so the sample clause of the inverse law
carries its stated hypothesis). -/
@[expose] def invStepState (p : WarpParams)
    (s : WarpState) : WarpState where
  tilt := tiltAdd p.forced
    (tiltScale (1 / p.retention)
      (rotInv p.rotA p.rotB (deviation p s)))
  deltaLogL := s.deltaLogL - p.batchGain
  sample := s.sample - p.batchSize

theorem deviation_invStep (p : WarpParams) (s : WarpState) :
    deviation p (invStepState p s) =
      tiltScale (1 / p.retention)
        (rotInv p.rotA p.rotB (deviation p s)) := by
  unfold deviation invStepState
  simp only []
  rw [tiltSub_add_cancel]
  rfl

/-- **Main 4: the step is invertible.** For nonzero
retention and unit precession, the explicit inverse
step undoes one specified step and is undone by it:
tilt and accumulator unconditionally, sample under
the stated batch hypothesis. The dynamics loses no
information in finite time; in particular distinct
initial tilts never merge, which the attainment
module uses. -/
theorem step_invertible {p : WarpParams}
    (hr : p.retention ≠ 0)
    (hunit : p.rotA * p.rotA + p.rotB * p.rotB = 1)
    (s : WarpState) :
    (stepState p (invStepState p s)).tilt = s.tilt ∧
      (stepState p (invStepState p s)).deltaLogL =
        s.deltaLogL ∧
      (invStepState p (stepState p s)).tilt = s.tilt ∧
      (invStepState p (stepState p s)).deltaLogL =
        s.deltaLogL ∧
      (invStepState p (stepState p s)).sample =
        s.sample ∧
      (p.batchSize ≤ s.sample →
        (stepState p (invStepState p s)).sample =
          s.sample) := by
  have hscale : p.retention * (1 / p.retention) = 1 := by
    grind
  have hscale' : (1 / p.retention) * p.retention = 1 := by
    grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tilt_step, deviation_invStep, rot_scale,
      rot_rotInv hunit, tiltScale_scale, hscale,
      tiltScale_one]
    exact tiltAdd_sub_cancel _ _
  · simp only [stepState, invStepState]; grind
  · rw [show (invStepState p (stepState p s)).tilt =
        tiltAdd p.forced
          (tiltScale (1 / p.retention)
            (rotInv p.rotA p.rotB
              (deviation p (stepState p s)))) from rfl,
      deviation_step, rotInv_scale, rotInv_rot hunit,
      tiltScale_scale, hscale', tiltScale_one]
    exact tiltAdd_sub_cancel _ _
  · simp only [invStepState, stepState]; grind
  · simp only [invStepState, stepState]; omega
  · intro hle
    simp only [stepState, invStepState]
    omega

/-- Distinct initial tilts stay distinct under
evolution, for nonzero retention and unit
precession: the evolved deviation determines the
initial deviation. -/
theorem deviation_evolve_injective {p : WarpParams}
    (hr : p.retention ≠ 0)
    (hunit : p.rotA * p.rotA + p.rotB * p.rotB = 1)
    {s u : WarpState} (t : Nat)
    (h : deviation p (evolve p s t) =
      deviation p (evolve p u t)) :
    deviation p s = deviation p u := by
  rw [deviation_evolve, deviation_evolve] at h
  have hpow : powR p.retention t ≠ 0 := powR_ne_zero hr t
  have hrot : rotPow p.rotA p.rotB t (deviation p s) =
      rotPow p.rotA p.rotB t (deviation p u) := by
    apply tilt_ext
    · have hx := congrArg Tilt.x h
      simp [tiltScale] at hx
      grind
    · have hy := congrArg Tilt.y h
      simp [tiltScale] at hy
      grind
  have h1 := congrArg (rotPowInv p.rotA p.rotB t) hrot
  rwa [rotPowInv_rotPow hunit, rotPowInv_rotPow hunit]
    at h1

/-! ## Strict contraction -/

/-- **Main 5: strict contraction without arrival.**
For unit precession and retention in `(0, 1)`, a
state off the forced plane moves strictly closer at
every step, its squared distance stays positive at
every finite time, and the one-step distance ratio
is exactly `retention ^ 2`. Approach is strict;
arrival in finite time does not happen. -/
theorem contraction_strict_decrease {p : WarpParams}
    (hunit : p.rotA * p.rotA + p.rotB * p.rotB = 1)
    (hr0 : 0 < p.retention) (hr1 : p.retention < 1)
    {s : WarpState} (hs : s.tilt ≠ p.forced) (t : Nat) :
    distSq (evolve p s (t + 1)).tilt p.forced <
        distSq (evolve p s t).tilt p.forced ∧
      0 < distSq (evolve p s t).tilt p.forced ∧
      distSq (stepState p s).tilt p.forced =
        (p.retention * p.retention) *
          distSq s.tilt p.forced := by
  have hpos := distSq_evolve_pos hunit
    (by grind : p.retention ≠ 0) hs t
  refine ⟨?_, hpos, distSq_step_unit hunit s⟩
  have hstep : distSq (evolve p s (t + 1)).tilt p.forced =
      (p.retention * p.retention) *
        distSq (evolve p s t).tilt p.forced := by
    rw [evolve_succ]
    exact distSq_step_unit hunit _
  rw [hstep]
  have hr2 : p.retention * p.retention < 1 := by
    have h := Rat.mul_lt_mul_of_pos_right hr1 hr0
    grind
  have hmul := Rat.mul_lt_mul_of_pos_right hr2 hpos
  grind

/-- Alignment with a declared direction under
identity precession: the evolved alignment is the
forced alignment plus the contracted initial
alignment deviation. The falsification module reads
wrong-direction persistence off this formula. -/
theorem alignment_evolve_identity {p : WarpParams}
    (ha : p.rotA = 1) (hb : p.rotB = 0)
    (s : WarpState) (u : Tilt) (t : Nat) :
    dot (evolve p s t).tilt u =
      dot p.forced u +
        powR p.retention t * dot (deviation p s) u := by
  have hrot : rotPow p.rotA p.rotB t (deviation p s) =
      deviation p s := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [rotPow_succ, ih]
      apply tilt_ext <;> simp [rot, ha, hb] <;> grind
  rw [tilt_evolve, hrot, dot_add_left, dot_scale_left]

end

end LeanPool.PlanetYWarpEvolution
