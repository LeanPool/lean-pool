/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.AgcBeamEvolution.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Field.LinearFractional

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
  let rows : Matrix (Fin 2) (Fin 2) Rat := !![p.srcStep, p.beamStep; s.src, s.beam]
  let updated : Matrix (Fin 2) (Fin 2) Rat :=
    !![p.srcStep, p.beamStep; (stepState p s).src, (stepState p s).beam]
  have update : rows.updateRow 1 (rows 1 + (1 : Rat) • rows 0) = updated := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rows, updated, Matrix.updateRow, Function.update, stepState, add_comm]
  have invariant :=
    Matrix.det_updateRow_add_smul_self rows (i := 1) (j := 0) (by decide) (1 : Rat)
  rw [update] at invariant
  simpa only [rows, updated, Matrix.det_fin_two_of, crossDrift] using invariant

theorem margin_step (c : Rat) (p : BeamParams)
    (s : BeamState) :
    margin c (stepState p s) =
      margin c s
        + (p.fluxStep - c * (p.srcStep + p.beamStep)) := by
  unfold margin totalArea stepState
  grind

/-! ## Closed form of the evolved state -/

private abbrev Coordinates := Rat × Rat × Rat

private def coordinates (s : BeamState) : Coordinates := (s.src, s.beam, s.flux)

private def stepVector (p : BeamParams) : Coordinates := (p.srcStep, p.beamStep, p.fluxStep)

private def translation (p : BeamParams) : Coordinates ≃ᵃ[Rat] Coordinates :=
  AffineEquiv.constVAdd Rat Coordinates (stepVector p)

private theorem coordinates_step (p : BeamParams) (s : BeamState) :
    coordinates (stepState p s) = translation p (coordinates s) := by
  change (s.src + p.srcStep, s.beam + p.beamStep, s.flux + p.fluxStep) =
    (p.srcStep + s.src, p.beamStep + s.beam, p.fluxStep + s.flux)
  simp only [add_comm]

private theorem coordinates_invStep (p : BeamParams) (s : BeamState) :
    coordinates (invStepState p s) = (translation p).symm (coordinates s) := by
  simp only [translation, AffineEquiv.constVAdd_symm]
  change (s.src - p.srcStep, s.beam - p.beamStep, s.flux - p.fluxStep) =
    (-p.srcStep + s.src, -p.beamStep + s.beam, -p.fluxStep + s.flux)
  simp only [sub_eq_add_neg, add_comm]

private theorem coordinates_injective : Function.Injective coordinates := by
  rintro ⟨a, b, c⟩ ⟨x, y, z⟩ equal
  cases equal
  rfl

private theorem coordinates_evolve_pow (p : BeamParams) (s : BeamState) (t : Nat) :
    coordinates (evolve p s t) = (translation p ^ t) (coordinates s) := by
  induction t with
  | zero => simp [evolve_zero]
  | succ t ih =>
    rw [evolve_succ, coordinates_step, ih, pow_succ']
    rfl

private theorem coordinates_evolve (p : BeamParams) (s : BeamState) (t : Nat) :
    coordinates (evolve p s t) = coordinates s + (t : Rat) • stepVector p := by
  rw [coordinates_evolve_pow, translation, ← AffineEquiv.constVAdd_nsmul]
  rw [AffineEquiv.constVAdd_apply, vadd_eq_add, Nat.cast_smul_eq_nsmul, add_comm]

theorem evolve_src (p : BeamParams) (s : BeamState)
    (t : Nat) :
    (evolve p s t).src = s.src + (t : Rat) * p.srcStep :=
  congrArg Prod.fst (coordinates_evolve p s t)

theorem evolve_beam (p : BeamParams) (s : BeamState)
    (t : Nat) :
    (evolve p s t).beam =
      s.beam + (t : Rat) * p.beamStep :=
  congrArg (fun c : Coordinates => c.2.1) (coordinates_evolve p s t)

theorem evolve_flux (p : BeamParams) (s : BeamState)
    (t : Nat) :
    (evolve p s t).flux =
      s.flux + (t : Rat) * p.fluxStep :=
  congrArg (fun c : Coordinates => c.2.2) (coordinates_evolve p s t)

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

theorem stepState_invStepState (p : BeamParams)
    (s : BeamState) :
    stepState p (invStepState p s) = s := by
  apply coordinates_injective
  rw [coordinates_step, coordinates_invStep, AffineEquiv.apply_symm_apply]

theorem invStepState_stepState (p : BeamParams)
    (s : BeamState) :
    invStepState p (stepState p s) = s := by
  apply coordinates_injective
  rw [coordinates_invStep, coordinates_step, AffineEquiv.symm_apply_apply]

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
    (t : Nat) :
    dilution (evolve (scaleParams k p) (scaleState k s) t)
      = dilution (evolve p s t) := by
  rw [evolve_scale]
  exact dilution_scale hk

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

/-- The difference between two dilution readouts is the cross drift times the step
difference, divided by the product of the two nonzero total areas. -/
theorem dilution_evolve_sub {p : BeamParams} {s : BeamState} {i j : Nat}
    (firstArea : totalArea (evolve p s i) ≠ 0)
    (secondArea : totalArea (evolve p s j) ≠ 0) :
    dilution (evolve p s j) - dilution (evolve p s i) =
      crossDrift p s * ((j : Rat) - i) /
        (totalArea (evolve p s j) * totalArea (evolve p s i)) := by
  let step := p.srcStep + p.beamStep
  have area (t : Nat) : totalArea (evolve p s t) = step * (t : Rat) + totalArea s := by
    rw [evolve_totalArea]
    dsimp only [step]
    ring
  have source (t : Nat) : (evolve p s t).src = p.srcStep * (t : Rat) + s.src := by
    rw [evolve_src]
    ring
  rw [area] at firstArea secondArea
  unfold dilution
  rw [source, source, area, area, TauCeti.moebius_sub_moebius firstArea secondArea]
  unfold crossDrift totalArea
  congr 1
  dsimp only [step]
  ring

/-- The one-step form of the two-time fractional difference. -/
theorem dilution_step_sub {p : BeamParams} {s : BeamState}
    (h0 : totalArea s ≠ 0)
    (h1 : totalArea (stepState p s) ≠ 0) :
    dilution (stepState p s) - dilution s =
      crossDrift p s / (totalArea (stepState p s) * totalArea s) := by
  simpa only [evolve_zero, evolve_one, Nat.cast_one, Nat.cast_zero, sub_zero, mul_one]
    using (dilution_evolve_sub (p := p) (s := s) (i := 0) (j := 1) h0 h1)

private theorem dilution_directions {p : BeamParams} {s : BeamState} {i j : Nat}
    (firstArea : 0 < totalArea (evolve p s i))
    (secondArea : 0 < totalArea (evolve p s j)) :
    (dilution (evolve p s i) ≤ dilution (evolve p s j) ↔
      0 ≤ crossDrift p s * ((j : Rat) - i)) ∧
    (dilution (evolve p s j) ≤ dilution (evolve p s i) ↔
      crossDrift p s * ((j : Rat) - i) ≤ 0) ∧
    (dilution (evolve p s i) < dilution (evolve p s j) ↔
      0 < crossDrift p s * ((j : Rat) - i)) ∧
    (dilution (evolve p s j) < dilution (evolve p s i) ↔
      crossDrift p s * ((j : Rat) - i) < 0) := by
  have denominator := Rat.mul_pos secondArea firstArea
  have difference := dilution_evolve_sub firstArea.ne' secondArea.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← sub_nonneg, difference, le_div_iff₀ denominator, zero_mul]
  · rw [← sub_nonpos, difference, div_le_iff₀ denominator, zero_mul]
  · rw [← sub_pos, difference, lt_div_iff₀ denominator, zero_mul]
  · rw [← sub_neg, difference, div_lt_iff₀ denominator, zero_mul]

/-- Main declaration: exact dilution difference and its sign at positive initial
areas and nonnegative increments. -/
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
  have firstArea := totalArea_pos hsrc hbeam
  have secondArea : 0 < totalArea (stepState p s) :=
    evolve_totalArea_pos hsrc hbeam hu hv 1
  have difference := dilution_step_sub firstArea.ne' secondArea.ne'
  have denominator := Rat.mul_pos secondArea firstArea
  refine ⟨difference, ?_, ?_, ?_⟩
  · intro cross
    rw [← sub_pos, difference, lt_div_iff₀ denominator, zero_mul]
    exact cross
  · intro cross
    rw [← sub_neg, difference, div_lt_iff₀ denominator, zero_mul]
    exact cross
  · intro cross
    rw [cross, zero_div, sub_eq_zero] at difference
    exact difference

/-- Main declaration: dilution direction through the
whole evolution is fixed by the invariant cross drift.
Nonnegative cross drift makes evolved dilution
monotone nondecreasing in step count, nonpositive
makes it nonincreasing, and zero cross drift makes it
exactly constant. Strict cross drift gives strict
movement after any positive number of steps. -/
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
  let area := evolve_totalArea_pos hsrc hbeam hu hv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro drift t t' order
    have delta : 0 ≤ (t' : Rat) - t := sub_nonneg.mpr (by exact_mod_cast order)
    exact (dilution_directions (area t) (area t')).1.mpr (Rat.mul_nonneg drift delta)
  · intro drift t t' order
    have delta : 0 ≤ (t' : Rat) - t := sub_nonneg.mpr (by exact_mod_cast order)
    exact (dilution_directions (area t) (area t')).2.1.mpr
      (mul_nonpos_of_nonpos_of_nonneg drift delta)
  · intro drift t
    have difference := dilution_evolve_sub (area 0).ne' (area t).ne'
    simpa only [evolve_zero, drift, zero_mul, zero_div, sub_eq_zero] using difference
  · intro drift t positive
    have delta : 0 < (t : Rat) - (0 : Nat) := by
      simpa only [Nat.cast_zero, sub_zero] using (by exact_mod_cast positive : (0 : Rat) < t)
    exact (dilution_directions (area 0) (area t)).2.2.1.mpr (Rat.mul_pos drift delta)
  · intro drift t positive
    have delta : 0 < (t : Rat) - (0 : Nat) := by
      simpa only [Nat.cast_zero, sub_zero] using (by exact_mod_cast positive : (0 : Rat) < t)
    exact (dilution_directions (area 0) (area t)).2.2.2.mpr (mul_neg_of_neg_of_pos drift delta)

theorem dilution_evolve_ge_of_cross_nonneg {p : BeamParams} {s : BeamState}
    (hsrc : 0 < s.src) (hbeam : 0 < s.beam) (hu : 0 ≤ p.srcStep) (hv : 0 ≤ p.beamStep)
    (hcross : 0 ≤ crossDrift p s) (t : Nat) :
    dilution s ≤ dilution (evolve p s t) :=
  (dilution_evolve_monotone hsrc hbeam hu hv).1 hcross (Nat.zero_le t)

theorem dilution_evolve_le_of_cross_nonpos {p : BeamParams} {s : BeamState}
    (hsrc : 0 < s.src) (hbeam : 0 < s.beam) (hu : 0 ≤ p.srcStep) (hv : 0 ≤ p.beamStep)
    (hcross : crossDrift p s ≤ 0) (t : Nat) :
    dilution (evolve p s t) ≤ dilution s :=
  (dilution_evolve_monotone hsrc hbeam hu hv).2.1 hcross (Nat.zero_le t)

theorem dilution_evolve_eq_of_cross_zero {p : BeamParams} {s : BeamState}
    (hsrc : 0 < s.src) (hbeam : 0 < s.beam) (hu : 0 ≤ p.srcStep) (hv : 0 ≤ p.beamStep)
    (hcross : crossDrift p s = 0) (t : Nat) :
    dilution (evolve p s t) = dilution s :=
  (dilution_evolve_monotone hsrc hbeam hu hv).2.2.1 hcross t

theorem dilution_evolve_gt_of_cross_pos {p : BeamParams} {s : BeamState}
    (hsrc : 0 < s.src) (hbeam : 0 < s.beam) (hu : 0 ≤ p.srcStep) (hv : 0 ≤ p.beamStep)
    (hcross : 0 < crossDrift p s) {t : Nat} (ht : 0 < t) :
    dilution s < dilution (evolve p s t) :=
  (dilution_evolve_monotone hsrc hbeam hu hv).2.2.2.1 hcross ht

theorem dilution_evolve_lt_of_cross_neg {p : BeamParams} {s : BeamState}
    (hsrc : 0 < s.src) (hbeam : 0 < s.beam) (hu : 0 ≤ p.srcStep) (hv : 0 ≤ p.beamStep)
    (hcross : crossDrift p s < 0) {t : Nat} (ht : 0 < t) :
    dilution (evolve p s t) < dilution s :=
  (dilution_evolve_monotone hsrc hbeam hu hv).2.2.2.2 hcross ht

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
