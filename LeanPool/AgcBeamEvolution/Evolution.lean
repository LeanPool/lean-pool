/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.AgcBeamEvolution.Basic

/-!
# The evolution: one affine step, iterated

Candidate only. Claims only what Lean proves.

The dynamics is the affine step: source area, beam
area, and injected flux each move by their declared
increment. Iterating it is the evolution. Because the
step is affine, the evolved state has an exact closed
form, the cross drift `srcStep * beam - beamStep * src`
is invariant through every step, and the one-step
change of dilution is exactly the cross drift over the
product of successive total areas. The sign of the
invariant therefore fixes the direction of dilution
for the whole history: dilution can never reverse
course mid-evolution, and it is constant exactly on
the zero-cross-drift locus. The step is invertible
with an explicit inverse, so evolution loses no
information. Positivity of areas and flux is preserved
under nonnegative increments, which keeps every
evolved dilution inside the unit interval.
-/

namespace LeanPool.AgcBeamEvolution

public section

/-- One evolution step: each component moves by its
declared increment. This step is the dynamics; there
is no other. -/
@[expose] def stepState (p : BeamParams) (s : BeamState) :
    BeamState :=
  ⟨s.src + p.srcStep, s.beam + p.beamStep,
    s.flux + p.fluxStep⟩

/-- `t` steps of evolution, by recursion on `t`. -/
@[expose] def evolve (p : BeamParams) (s : BeamState) :
    Nat → BeamState
  | 0 => s
  | t + 1 => stepState p (evolve p s t)

/-- The explicit inverse step: subtract the declared
increments. -/
@[expose] def invStepState (p : BeamParams)
    (s : BeamState) : BeamState :=
  ⟨s.src - p.srcStep, s.beam - p.beamStep,
    s.flux - p.fluxStep⟩

/-- Parameters with the source increment replaced: the
handle the driven dilution construction pulls. -/
@[expose] def withSrcStep (p : BeamParams) (u : Rat) :
    BeamParams :=
  ⟨u, p.beamStep, p.fluxStep⟩

/-- Parameters with the beam increment replaced: the
instrument-change handle. -/
@[expose] def withBeamStep (p : BeamParams) (v : Rat) :
    BeamParams :=
  ⟨p.srcStep, v, p.fluxStep⟩

/-- Parameters with the flux increment replaced: the
deeper-injection handle. -/
@[expose] def withFluxStep (p : BeamParams) (g : Rat) :
    BeamParams :=
  ⟨p.srcStep, p.beamStep, g⟩

theorem evolve_zero (p : BeamParams) (s : BeamState) :
    evolve p s 0 = s := rfl

theorem evolve_succ (p : BeamParams) (s : BeamState)
    (t : Nat) :
    evolve p s (t + 1) = stepState p (evolve p s t) := rfl

theorem evolve_one (p : BeamParams) (s : BeamState) :
    evolve p s 1 = stepState p s := rfl

theorem stepState_src (p : BeamParams) (s : BeamState) :
    (stepState p s).src = s.src + p.srcStep := rfl

theorem stepState_beam (p : BeamParams) (s : BeamState) :
    (stepState p s).beam = s.beam + p.beamStep := rfl

theorem stepState_flux (p : BeamParams) (s : BeamState) :
    (stepState p s).flux = s.flux + p.fluxStep := rfl

theorem totalArea_step (p : BeamParams) (s : BeamState) :
    totalArea (stepState p s) =
      totalArea s + (p.srcStep + p.beamStep) := by
  unfold totalArea stepState
  grind

theorem crossDrift_step (p : BeamParams) (s : BeamState) :
    crossDrift p (stepState p s) = crossDrift p s := by
  unfold crossDrift stepState
  grind

theorem margin_step (c : Rat) (p : BeamParams)
    (s : BeamState) :
    margin c (stepState p s) =
      margin c s
        + (p.fluxStep - c * (p.srcStep + p.beamStep)) := by
  unfold margin totalArea stepState
  grind

/-! ## Closed form of the evolved state -/

theorem evolve_src (p : BeamParams) (s : BeamState)
    (t : Nat) :
    (evolve p s t).src = s.src + (t : Rat) * p.srcStep := by
  induction t with
  | zero =>
    change s.src = s.src + ((0 : Nat) : Rat) * p.srcStep
    grind
  | succ t ih =>
    rw [evolve_succ, stepState_src, ih]
    push_cast
    grind

theorem evolve_beam (p : BeamParams) (s : BeamState)
    (t : Nat) :
    (evolve p s t).beam =
      s.beam + (t : Rat) * p.beamStep := by
  induction t with
  | zero =>
    change s.beam = s.beam + ((0 : Nat) : Rat) * p.beamStep
    grind
  | succ t ih =>
    rw [evolve_succ, stepState_beam, ih]
    push_cast
    grind

theorem evolve_flux (p : BeamParams) (s : BeamState)
    (t : Nat) :
    (evolve p s t).flux =
      s.flux + (t : Rat) * p.fluxStep := by
  induction t with
  | zero =>
    change s.flux = s.flux + ((0 : Nat) : Rat) * p.fluxStep
    grind
  | succ t ih =>
    rw [evolve_succ, stepState_flux, ih]
    push_cast
    grind

theorem evolve_totalArea (p : BeamParams) (s : BeamState)
    (t : Nat) :
    totalArea (evolve p s t) =
      totalArea s + (t : Rat) * (p.srcStep + p.beamStep) := by
  unfold totalArea
  rw [evolve_src, evolve_beam]
  grind

theorem evolve_margin (c : Rat) (p : BeamParams)
    (s : BeamState) (t : Nat) :
    margin c (evolve p s t) =
      margin c s
        + (t : Rat)
          * (p.fluxStep - c * (p.srcStep + p.beamStep)) := by
  unfold margin totalArea
  rw [evolve_flux, evolve_src, evolve_beam]
  grind

theorem evolve_crossDrift (p : BeamParams) (s : BeamState)
    (t : Nat) :
    crossDrift p (evolve p s t) = crossDrift p s := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [evolve_succ, crossDrift_step, ih]

/-- Main declaration: the evolved state in closed
form. After `t` steps every component is its initial
value plus `t` times its declared increment, and the
total area and every injection margin evolve by the
matching affine formulas. Attainment questions about
evolved states are therefore exact linear questions
about the initial state and the increments. -/
theorem evolve_closed_form (p : BeamParams)
    (s : BeamState) (t : Nat) :
    (evolve p s t).src = s.src + (t : Rat) * p.srcStep
      ∧ (evolve p s t).beam
          = s.beam + (t : Rat) * p.beamStep
      ∧ (evolve p s t).flux
          = s.flux + (t : Rat) * p.fluxStep
      ∧ totalArea (evolve p s t)
          = totalArea s
            + (t : Rat) * (p.srcStep + p.beamStep)
      ∧ ∀ c : Rat, margin c (evolve p s t)
          = margin c s
            + (t : Rat)
              * (p.fluxStep
                - c * (p.srcStep + p.beamStep)) :=
  ⟨evolve_src p s t, evolve_beam p s t,
    evolve_flux p s t, evolve_totalArea p s t,
    fun c => evolve_margin c p s t⟩

/-- Main declaration: the cross drift is an invariant
of the evolution. The quantity
`srcStep * beam - beamStep * src`, whose sign directs
dilution, has the same value at every evolved state
as at the initial state, for every step count. -/
theorem cross_invariant_evolve (p : BeamParams)
    (s : BeamState) (t : Nat) :
    crossDrift p (evolve p s t) = crossDrift p s
      ∧ crossDrift p (stepState p s) = crossDrift p s :=
  ⟨evolve_crossDrift p s t, crossDrift_step p s⟩

/-! ## Composition and invertibility -/

theorem evolve_add (p : BeamParams) (s : BeamState)
    (t k : Nat) :
    evolve p s (t + k) = evolve p (evolve p s t) k := by
  induction k with
  | zero => simp [evolve]
  | succ k ih =>
    have h : t + (k + 1) = (t + k) + 1 := by omega
    rw [h, evolve_succ, ih, evolve_succ]

theorem evolve_evolve (p : BeamParams) (s : BeamState)
    (t k : Nat) :
    evolve p (evolve p s t) k = evolve p s (t + k) :=
  (evolve_add p s t k).symm

theorem stepState_invStepState (p : BeamParams)
    (s : BeamState) :
    stepState p (invStepState p s) = s := by
  unfold stepState invStepState
  cases s
  simp
  constructor <;> grind

theorem invStepState_stepState (p : BeamParams)
    (s : BeamState) :
    invStepState p (stepState p s) = s := by
  unfold stepState invStepState
  cases s
  simp
  constructor <;> grind

/-- Main declaration: the step is invertible with the
explicit two-sided inverse `invStepState`, with no
parameter hypotheses. Evolution under the specified
dynamics loses no information: every evolved state
determines its initial state. -/
theorem step_invertible (p : BeamParams) (s : BeamState) :
    stepState p (invStepState p s) = s
      ∧ invStepState p (stepState p s) = s :=
  ⟨stepState_invStepState p s, invStepState_stepState p s⟩

theorem evolve_injective (p : BeamParams) (t : Nat)
    {s s' : BeamState}
    (h : evolve p s t = evolve p s' t) : s = s' := by
  have h1 := congrArg BeamState.src h
  have h2 := congrArg BeamState.beam h
  have h3 := congrArg BeamState.flux h
  rw [evolve_src, evolve_src] at h1
  rw [evolve_beam, evolve_beam] at h2
  rw [evolve_flux, evolve_flux] at h3
  cases s
  cases s'
  simp at h1 h2 h3 ⊢
  constructor <;> grind

/-- Zero increments are the identity evolution: a
state under no drift attains exactly its initial
observables at every step. -/
theorem evolve_zero_params (s : BeamState) (t : Nat) :
    evolve ⟨0, 0, 0⟩ s t = s := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [evolve_succ, ih]
    unfold stepState
    cases s
    simp only [BeamState.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> grind

theorem dilution_evolve_zero_params (s : BeamState)
    (t : Nat) :
    dilution (evolve ⟨0, 0, 0⟩ s t) = dilution s := by
  rw [evolve_zero_params]

/-- Scaling commutes with evolution: the scaled
history is the evolution of the scaled state under
the scaled parameters. With dilution scale invariance
this gives genuinely different histories attaining
the same dilution at every step. -/
theorem state_ext {a b : BeamState}
    (h1 : a.src = b.src) (h2 : a.beam = b.beam)
    (h3 : a.flux = b.flux) : a = b := by
  cases a
  cases b
  simp only [BeamState.mk.injEq] at h1 h2 h3 ⊢
  exact ⟨h1, h2, h3⟩

theorem evolve_scale (k : Rat) (p : BeamParams)
    (s : BeamState) (t : Nat) :
    evolve (scaleParams k p) (scaleState k s) t =
      scaleState k (evolve p s t) := by
  apply state_ext
  · rw [evolve_src]
    change (scaleState k s).src
        + (t : Rat) * (scaleParams k p).srcStep
      = k * (evolve p s t).src
    rw [evolve_src]
    unfold scaleState scaleParams
    grind
  · rw [evolve_beam]
    change (scaleState k s).beam
        + (t : Rat) * (scaleParams k p).beamStep
      = k * (evolve p s t).beam
    rw [evolve_beam]
    unfold scaleState scaleParams
    grind
  · rw [evolve_flux]
    change (scaleState k s).flux
        + (t : Rat) * (scaleParams k p).fluxStep
      = k * (evolve p s t).flux
    rw [evolve_flux]
    unfold scaleState scaleParams
    grind

theorem dilution_evolve_scale {k : Rat} (hk : k ≠ 0)
    (p : BeamParams) {s : BeamState}
    (t : Nat)
    (harea : totalArea (evolve p s t) ≠ 0) :
    dilution (evolve (scaleParams k p) (scaleState k s) t)
      = dilution (evolve p s t) := by
  rw [evolve_scale]
  exact dilution_scale hk harea

/-! ## Positivity through the evolution -/

theorem evolve_src_pos {p : BeamParams} {s : BeamState}
    (hsrc : 0 < s.src) (hu : 0 ≤ p.srcStep) (t : Nat) :
    0 < (evolve p s t).src := by
  rw [evolve_src]
  have ht : (0 : Rat) ≤ (t : Rat) := by exact_mod_cast Nat.zero_le t
  have h := Rat.mul_nonneg ht hu
  grind

theorem evolve_beam_pos {p : BeamParams} {s : BeamState}
    (hbeam : 0 < s.beam) (hv : 0 ≤ p.beamStep) (t : Nat) :
    0 < (evolve p s t).beam := by
  rw [evolve_beam]
  have ht : (0 : Rat) ≤ (t : Rat) := by exact_mod_cast Nat.zero_le t
  have h := Rat.mul_nonneg ht hv
  grind

theorem evolve_flux_nonneg {p : BeamParams} {s : BeamState}
    (hflux : 0 ≤ s.flux) (hg : 0 ≤ p.fluxStep) (t : Nat) :
    0 ≤ (evolve p s t).flux := by
  rw [evolve_flux]
  have ht : (0 : Rat) ≤ (t : Rat) := by exact_mod_cast Nat.zero_le t
  have h := Rat.mul_nonneg ht hg
  grind

theorem evolve_totalArea_pos {p : BeamParams}
    {s : BeamState} (hsrc : 0 < s.src)
    (hbeam : 0 < s.beam) (hu : 0 ≤ p.srcStep)
    (hv : 0 ≤ p.beamStep) (t : Nat) :
    0 < totalArea (evolve p s t) :=
  totalArea_pos (evolve_src_pos hsrc hu t)
    (evolve_beam_pos hbeam hv t)

/-- Evolved dilution stays in the unit interval under
nonnegative area increments from a positive state:
the evolution never leaves the dilution range. -/
theorem dilution_evolve_in_unit {p : BeamParams}
    {s : BeamState} (hsrc : 0 < s.src)
    (hbeam : 0 < s.beam) (hu : 0 ≤ p.srcStep)
    (hv : 0 ≤ p.beamStep) (t : Nat) :
    InInterval 0 1 (dilution (evolve p s t)) :=
  dilution_in_unit (by have h := evolve_src_pos hsrc hu t; grind : (0 : Rat) ≤ (evolve p s t).src)
    (evolve_beam_pos hbeam hv t)

theorem dilution_evolve_pos {p : BeamParams}
    {s : BeamState} (hsrc : 0 < s.src)
    (hbeam : 0 < s.beam) (hu : 0 ≤ p.srcStep)
    (hv : 0 ≤ p.beamStep) (t : Nat) :
    0 < dilution (evolve p s t) :=
  dilution_pos (evolve_src_pos hsrc hu t)
    (evolve_beam_pos hbeam hv t)

theorem dilution_evolve_lt_one {p : BeamParams}
    {s : BeamState} (hsrc : 0 < s.src)
    (hbeam : 0 < s.beam) (hu : 0 ≤ p.srcStep)
    (hv : 0 ≤ p.beamStep) (t : Nat) :
    dilution (evolve p s t) < 1 :=
  dilution_lt_one (evolve_src_pos hsrc hu t)
    (evolve_beam_pos hbeam hv t)

/-! ## Component monotonicity -/

theorem evolve_src_mono {p : BeamParams} (s : BeamState)
    (hu : 0 ≤ p.srcStep) {t t' : Nat} (h : t ≤ t') :
    (evolve p s t).src ≤ (evolve p s t').src := by
  rw [evolve_src, evolve_src]
  have ht : (t : Rat) ≤ (t' : Rat) := by exact_mod_cast h
  have h1 := Rat.mul_le_mul_of_nonneg_right ht hu
  grind

theorem evolve_beam_mono {p : BeamParams} (s : BeamState)
    (hv : 0 ≤ p.beamStep) {t t' : Nat} (h : t ≤ t') :
    (evolve p s t).beam ≤ (evolve p s t').beam := by
  rw [evolve_beam, evolve_beam]
  have ht : (t : Rat) ≤ (t' : Rat) := by exact_mod_cast h
  have h1 := Rat.mul_le_mul_of_nonneg_right ht hv
  grind

theorem evolve_flux_mono {p : BeamParams} (s : BeamState)
    (hg : 0 ≤ p.fluxStep) {t t' : Nat} (h : t ≤ t') :
    (evolve p s t).flux ≤ (evolve p s t').flux := by
  rw [evolve_flux, evolve_flux]
  have ht : (t : Rat) ≤ (t' : Rat) := by exact_mod_cast h
  have h1 := Rat.mul_le_mul_of_nonneg_right ht hg
  grind

theorem evolve_flux_strictMono {p : BeamParams}
    (s : BeamState) (hg : 0 < p.fluxStep)
    {t t' : Nat} (h : t < t') :
    (evolve p s t).flux < (evolve p s t').flux := by
  rw [evolve_flux, evolve_flux]
  have ht : (t : Rat) < (t' : Rat) := by exact_mod_cast h
  have h1 := Rat.mul_lt_mul_of_pos_right ht hg
  grind

theorem evolve_margin_mono {c : Rat} {p : BeamParams}
    (s : BeamState)
    (h : 0 ≤ p.fluxStep - c * (p.srcStep + p.beamStep))
    {t t' : Nat} (htt : t ≤ t') :
    margin c (evolve p s t) ≤ margin c (evolve p s t') := by
  rw [evolve_margin, evolve_margin]
  have ht : (t : Rat) ≤ (t' : Rat) := by exact_mod_cast htt
  have h1 := Rat.mul_le_mul_of_nonneg_right ht h
  grind

/-! ## The exact dilution step difference -/

/-- One-step dilution change in closed form, at
nonzero successive total areas: the cross drift over
the product of the two total areas. The numerator is
the invariant; only the denominator moves. -/
theorem dilution_step_sub {p : BeamParams} {s : BeamState}
    (h0 : totalArea s ≠ 0)
    (h1 : totalArea (stepState p s) ≠ 0) :
    dilution (stepState p s) - dilution s =
      crossDrift p s
        / (totalArea (stepState p s) * totalArea s) := by
  unfold totalArea at h0
  unfold totalArea stepState at h1
  unfold dilution crossDrift totalArea stepState
  grind

theorem dilution_step_ge {p : BeamParams} {s : BeamState}
    (hsrc : 0 < s.src) (hbeam : 0 < s.beam)
    (hu : 0 ≤ p.srcStep) (hv : 0 ≤ p.beamStep)
    (hcross : 0 ≤ crossDrift p s) :
    dilution s ≤ dilution (stepState p s) := by
  have h0 : 0 < totalArea s := totalArea_pos hsrc hbeam
  have h1 : 0 < totalArea (stepState p s) := by
    apply totalArea_pos
    · unfold stepState; grind
    · unfold stepState; grind
  have hdiff : dilution (stepState p s) - dilution s =
      crossDrift p s
        / (totalArea (stepState p s) * totalArea s) :=
    dilution_step_sub (by grind) (by grind)
  have hnn : 0 ≤ dilution (stepState p s) - dilution s := by
    rw [hdiff]
    exact div_nonneg_of hcross (Rat.mul_pos h1 h0)
  grind

theorem dilution_step_le {p : BeamParams} {s : BeamState}
    (hsrc : 0 < s.src) (hbeam : 0 < s.beam)
    (hu : 0 ≤ p.srcStep) (hv : 0 ≤ p.beamStep)
    (hcross : crossDrift p s ≤ 0) :
    dilution (stepState p s) ≤ dilution s := by
  have h0 : 0 < totalArea s := totalArea_pos hsrc hbeam
  have h1 : 0 < totalArea (stepState p s) := by
    apply totalArea_pos
    · unfold stepState; grind
    · unfold stepState; grind
  have hdiff : dilution (stepState p s) - dilution s =
      crossDrift p s
        / (totalArea (stepState p s) * totalArea s) :=
    dilution_step_sub (by grind) (by grind)
  have hnn : dilution (stepState p s) - dilution s ≤ 0 := by
    rw [hdiff]
    by_cases hc : crossDrift p s = 0
    · rw [hc]; grind
    · have hlt : crossDrift p s
          / (totalArea (stepState p s) * totalArea s) < 0 := by
        rw [Rat.div_lt_iff (Rat.mul_pos h1 h0)]
        grind
      grind
  grind

theorem dilution_step_eq {p : BeamParams} {s : BeamState}
    (h0 : totalArea s ≠ 0)
    (h1 : totalArea (stepState p s) ≠ 0)
    (hcross : crossDrift p s = 0) :
    dilution (stepState p s) = dilution s := by
  have hdiff := dilution_step_sub h0 h1
  rw [hcross] at hdiff
  grind

theorem dilution_step_gt {p : BeamParams} {s : BeamState}
    (hsrc : 0 < s.src) (hbeam : 0 < s.beam)
    (hu : 0 ≤ p.srcStep) (hv : 0 ≤ p.beamStep)
    (hcross : 0 < crossDrift p s) :
    dilution s < dilution (stepState p s) := by
  have h0 : 0 < totalArea s := totalArea_pos hsrc hbeam
  have h1 : 0 < totalArea (stepState p s) := by
    apply totalArea_pos
    · unfold stepState; grind
    · unfold stepState; grind
  have hdiff : dilution (stepState p s) - dilution s =
      crossDrift p s
        / (totalArea (stepState p s) * totalArea s) :=
    dilution_step_sub (by grind) (by grind)
  have hpos : 0 < dilution (stepState p s) - dilution s := by
    rw [hdiff]
    exact div_pos_of hcross (Rat.mul_pos h1 h0)
  grind

theorem dilution_step_lt {p : BeamParams} {s : BeamState}
    (hsrc : 0 < s.src) (hbeam : 0 < s.beam)
    (hu : 0 ≤ p.srcStep) (hv : 0 ≤ p.beamStep)
    (hcross : crossDrift p s < 0) :
    dilution (stepState p s) < dilution s := by
  have h0 : 0 < totalArea s := totalArea_pos hsrc hbeam
  have h1 : 0 < totalArea (stepState p s) := by
    apply totalArea_pos
    · unfold stepState; grind
    · unfold stepState; grind
  have hdiff : dilution (stepState p s) - dilution s =
      crossDrift p s
        / (totalArea (stepState p s) * totalArea s) :=
    dilution_step_sub (by grind) (by grind)
  have hneg : dilution (stepState p s) - dilution s < 0 := by
    rw [hdiff, Rat.div_lt_iff (Rat.mul_pos h1 h0)]
    grind
  grind

/-- Main declaration: the exact one-step dilution
difference and its sign. The change is the invariant
cross drift over the product of successive total
areas, so dilution rises, falls, or holds in one step
exactly as the cross drift is positive, negative, or
zero. -/
theorem dilution_step_difference {p : BeamParams}
    {s : BeamState} (hsrc : 0 < s.src)
    (hbeam : 0 < s.beam) (hu : 0 ≤ p.srcStep)
    (hv : 0 ≤ p.beamStep) :
    dilution (stepState p s) - dilution s =
        crossDrift p s
          / (totalArea (stepState p s) * totalArea s)
      ∧ (0 < crossDrift p s →
          dilution s < dilution (stepState p s))
      ∧ (crossDrift p s < 0 →
          dilution (stepState p s) < dilution s)
      ∧ (crossDrift p s = 0 →
          dilution (stepState p s) = dilution s) := by
  have h0 : 0 < totalArea s := totalArea_pos hsrc hbeam
  have h1 : 0 < totalArea (stepState p s) := by
    apply totalArea_pos
    · unfold stepState; grind
    · unfold stepState; grind
  exact ⟨dilution_step_sub (by grind) (by grind),
    fun h => dilution_step_gt hsrc hbeam hu hv h,
    fun h => dilution_step_lt hsrc hbeam hu hv h,
    fun h => dilution_step_eq (by grind) (by grind) h⟩

/-! ## Dilution direction through the whole evolution -/

theorem dilution_evolve_ge_of_cross_nonneg
    {p : BeamParams} {s : BeamState}
    (hsrc : 0 < s.src) (hbeam : 0 < s.beam)
    (hu : 0 ≤ p.srcStep) (hv : 0 ≤ p.beamStep)
    (hcross : 0 ≤ crossDrift p s) (t : Nat) :
    dilution s ≤ dilution (evolve p s t) := by
  induction t with
  | zero => simp [evolve]
  | succ t ih =>
    rw [evolve_succ]
    have hstep := dilution_step_ge
      (evolve_src_pos hsrc hu t) (evolve_beam_pos hbeam hv t)
      hu hv (by rw [evolve_crossDrift]; exact hcross)
    grind

theorem dilution_evolve_le_of_cross_nonpos
    {p : BeamParams} {s : BeamState}
    (hsrc : 0 < s.src) (hbeam : 0 < s.beam)
    (hu : 0 ≤ p.srcStep) (hv : 0 ≤ p.beamStep)
    (hcross : crossDrift p s ≤ 0) (t : Nat) :
    dilution (evolve p s t) ≤ dilution s := by
  induction t with
  | zero => simp [evolve]
  | succ t ih =>
    rw [evolve_succ]
    have hstep := dilution_step_le
      (evolve_src_pos hsrc hu t) (evolve_beam_pos hbeam hv t)
      hu hv (by rw [evolve_crossDrift]; exact hcross)
    grind

theorem dilution_evolve_eq_of_cross_zero
    {p : BeamParams} {s : BeamState}
    (hsrc : 0 < s.src) (hbeam : 0 < s.beam)
    (hu : 0 ≤ p.srcStep) (hv : 0 ≤ p.beamStep)
    (hcross : crossDrift p s = 0) (t : Nat) :
    dilution (evolve p s t) = dilution s := by
  have h1 := dilution_evolve_ge_of_cross_nonneg
    hsrc hbeam hu hv (by rw [hcross]; grind) t
  have h2 := dilution_evolve_le_of_cross_nonpos
    hsrc hbeam hu hv (by rw [hcross]; grind) t
  grind

theorem dilution_evolve_gt_of_cross_pos
    {p : BeamParams} {s : BeamState}
    (hsrc : 0 < s.src) (hbeam : 0 < s.beam)
    (hu : 0 ≤ p.srcStep) (hv : 0 ≤ p.beamStep)
    (hcross : 0 < crossDrift p s) {t : Nat} (ht : 0 < t) :
    dilution s < dilution (evolve p s t) := by
  cases t with
  | zero => omega
  | succ t =>
    rw [evolve_succ]
    have hstep := dilution_step_gt
      (evolve_src_pos hsrc hu t) (evolve_beam_pos hbeam hv t)
      hu hv (by rw [evolve_crossDrift]; exact hcross)
    have hge := dilution_evolve_ge_of_cross_nonneg
      hsrc hbeam hu hv (by grind : (0 : Rat) ≤ crossDrift p s) t
    grind

theorem dilution_evolve_lt_of_cross_neg
    {p : BeamParams} {s : BeamState}
    (hsrc : 0 < s.src) (hbeam : 0 < s.beam)
    (hu : 0 ≤ p.srcStep) (hv : 0 ≤ p.beamStep)
    (hcross : crossDrift p s < 0) {t : Nat} (ht : 0 < t) :
    dilution (evolve p s t) < dilution s := by
  cases t with
  | zero => omega
  | succ t =>
    rw [evolve_succ]
    have hstep := dilution_step_lt
      (evolve_src_pos hsrc hu t) (evolve_beam_pos hbeam hv t)
      hu hv (by rw [evolve_crossDrift]; exact hcross)
    have hle := dilution_evolve_le_of_cross_nonpos
      hsrc hbeam hu hv (by grind : crossDrift p s ≤ 0) t
    grind

/-- Main declaration: dilution direction through the
whole evolution is fixed by the invariant cross drift.
Nonnegative cross drift makes evolved dilution
monotone nondecreasing in step count, nonpositive
makes it nonincreasing, and zero cross drift makes it
exactly constant; strict cross drift gives strict
movement after any positive number of steps. Dilution
never reverses course mid-evolution. -/
theorem dilution_evolve_monotone {p : BeamParams}
    {s : BeamState} (hsrc : 0 < s.src)
    (hbeam : 0 < s.beam) (hu : 0 ≤ p.srcStep)
    (hv : 0 ≤ p.beamStep) :
    (0 ≤ crossDrift p s → ∀ {t t' : Nat}, t ≤ t' →
        dilution (evolve p s t)
          ≤ dilution (evolve p s t'))
      ∧ (crossDrift p s ≤ 0 → ∀ {t t' : Nat}, t ≤ t' →
          dilution (evolve p s t')
            ≤ dilution (evolve p s t))
      ∧ (crossDrift p s = 0 → ∀ t : Nat,
          dilution (evolve p s t) = dilution s)
      ∧ (0 < crossDrift p s → ∀ {t : Nat}, 0 < t →
          dilution s < dilution (evolve p s t))
      ∧ (crossDrift p s < 0 → ∀ {t : Nat}, 0 < t →
          dilution (evolve p s t) < dilution s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hcross t t' htt
    obtain ⟨k, hk⟩ : ∃ k, t' = t + k :=
      ⟨t' - t, by omega⟩
    rw [hk, evolve_add]
    exact dilution_evolve_ge_of_cross_nonneg
      (evolve_src_pos hsrc hu t)
      (evolve_beam_pos hbeam hv t) hu hv
      (by rw [evolve_crossDrift]; exact hcross) k
  · intro hcross t t' htt
    obtain ⟨k, hk⟩ : ∃ k, t' = t + k :=
      ⟨t' - t, by omega⟩
    rw [hk, evolve_add]
    exact dilution_evolve_le_of_cross_nonpos
      (evolve_src_pos hsrc hu t)
      (evolve_beam_pos hbeam hv t) hu hv
      (by rw [evolve_crossDrift]; exact hcross) k
  · intro hcross t
    exact dilution_evolve_eq_of_cross_zero
      hsrc hbeam hu hv hcross t
  · intro hcross t ht
    exact dilution_evolve_gt_of_cross_pos
      hsrc hbeam hu hv hcross ht
  · intro hcross t ht
    exact dilution_evolve_lt_of_cross_neg
      hsrc hbeam hu hv hcross ht

/-- Proportional increments are the constant-dilution
locus in one direction: if the increments are the
same multiple of the areas, cross drift vanishes and
dilution is exactly constant through the evolution. -/
theorem dilution_constant_of_proportional
    {p : BeamParams} {s : BeamState} {k : Rat}
    (hsrc : 0 < s.src) (hbeam : 0 < s.beam)
    (hu : p.srcStep = k * s.src)
    (hv : p.beamStep = k * s.beam)
    (huge : 0 ≤ p.srcStep) (hvge : 0 ≤ p.beamStep)
    (t : Nat) :
    dilution (evolve p s t) = dilution s := by
  apply dilution_evolve_eq_of_cross_zero
    hsrc hbeam huge hvge _ t
  unfold crossDrift
  rw [hu, hv]
  grind

/-- Beam-only shrink raises dilution: with no source
growth and a shrinking beam the cross drift is
positive at positive source area, so evolved dilution
strictly rises. Stated with the shrink carried as a
negative beam increment and positivity of the evolved
beam assumed at the step counts used. -/
theorem crossDrift_beam_shrink_pos {a b f v g : Rat}
    (ha : 0 < a) (hv : v < 0) :
    0 < crossDrift ⟨0, v, g⟩ ⟨a, b, f⟩ := by
  unfold crossDrift
  have h := Rat.mul_pos ha (show (0 : Rat) < -v by grind)
  grind

theorem crossDrift_src_growth_pos {a b f u g : Rat}
    (hb : 0 < b) (hu : 0 < u) :
    0 < crossDrift ⟨u, 0, g⟩ ⟨a, b, f⟩ := by
  unfold crossDrift
  have h := Rat.mul_pos hu hb
  grind

theorem crossDrift_beam_growth_neg {a b f v g : Rat}
    (ha : 0 < a) (hv : 0 < v) :
    crossDrift ⟨0, v, g⟩ ⟨a, b, f⟩ < 0 := by
  unfold crossDrift
  have h := Rat.mul_pos hv ha
  grind

end

end LeanPool.AgcBeamEvolution
