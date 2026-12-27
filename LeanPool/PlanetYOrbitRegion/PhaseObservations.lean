/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.PlanetYOrbitRegion.Evolution
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two projected phase observations

Two measurements of the same orbital-plane projection at known times constrain
the intervening rational unit rotation. When its sine is nonzero, they give
both coordinates at the first sample and uniquely recover the initial phase.
A singular sampling interval leaves precisely the two reflected unit phases
when both exist over the rationals.
-/

namespace LeanPool.PlanetYOrbitRegion

public section

/-- First orbital-plane phase coordinate after the specified number of steps. -/
@[expose] def phaseProjection (p : Params) (s : State) (time : Nat) : Rat :=
  (evolve p s time).phase.x

/-- Cosine and sine coefficients of the phase advance between two samples. -/
@[expose] def phaseAdvance (p : Params) (lag : Nat) : Vec :=
  rotPow p.phaseRotA p.phaseRotB lag ⟨1, 0⟩

/-- The first and second projected phase observations, separated by the given lag. -/
@[expose] def PhaseSamples (p : Params) (s : State) (first lag : Nat) (x y : Rat) : Prop :=
  phaseProjection p s first = x ∧ phaseProjection p s (first + lag) = y

/-- The projected phase is the first chart coordinate normalized by the known orbital radius. -/
theorem phaseProjection_eq_coordinate_div_radius (p : Params) (s : State) (time : Nat)
    (hr : s.radius ≠ 0) :
    phaseProjection p s time = (coordinate (evolve p s time)).x / s.radius := by
  simp [phaseProjection, coordinate, vecScale, evolve_radius, hr]

private theorem rotPow_eq_rotate_basis (a b : Rat) (n : Nat) (u : Vec) :
    rotPow a b n u =
      rot (rotPow a b n ⟨1, 0⟩).x (rotPow a b n ⟨1, 0⟩).y u := by
  induction n with
  | zero =>
    rw [rotPow_zero, rotPow_zero]
    apply vec_ext <;> simp [rot]
  | succ n ih =>
    rw [rotPow_succ, ih, rotPow_succ]
    apply vec_ext <;> simp only [rot] <;> ring

private theorem later_sample (p : Params) (s : State) (first lag : Nat) :
    phaseProjection p s (first + lag) =
      (phaseAdvance p lag).x * (evolve p s first).phase.x -
        (phaseAdvance p lag).y * (evolve p s first).phase.y := by
  unfold phaseProjection phaseAdvance
  rw [evolve_add, evolve_phase, rotPow_eq_rotate_basis]
  rfl

private theorem inverse_rotation_unit {a b : Rat} (hu : a * a + b * b = 1) :
    a * a + (-b) * (-b) = 1 := by linarith only [hu]

private theorem observed_phase_unit {p : Params} {s : State}
    (hu : p.phaseRotA * p.phaseRotA + p.phaseRotB * p.phaseRotB = 1)
    (hs : normSq s.phase = 1) (first : Nat) :
    normSq (evolve p s first).phase = 1 := by
  rw [evolve_phase, normSq_rotPow hu, hs]

private theorem initial_phase_eq_inverse {p : Params} {s : State}
    (hu : p.phaseRotA * p.phaseRotA + p.phaseRotB * p.phaseRotB = 1) {first : Nat} {w : Vec}
    (hw : (evolve p s first).phase = w) :
    s.phase = rotPow p.phaseRotA (-p.phaseRotB) first w := by
  rw [← hw, evolve_phase, rotPow_inv_cancel hu]

private theorem realized_cross_coordinate {a b x y v : Rat} (hb : b ≠ 0)
    (h : y = a * x - b * v) :
    v = (a * x - y) / b := by
  apply (eq_div_iff hb).2
  linarith only [h]

/-- Nonsingular samples recover the initial phase by undoing the first sample's rotation. -/
theorem phase_samples_identify_initial {p : Params} {s : State}
    (hu : p.phaseRotA * p.phaseRotA + p.phaseRotB * p.phaseRotB = 1)
    {first lag : Nat} {x y : Rat} (hb : (phaseAdvance p lag).y ≠ 0)
    (samples : PhaseSamples p s first lag x y) :
    s.phase = rotPow p.phaseRotA (-p.phaseRotB) first
      ⟨x, ((phaseAdvance p lag).x * x - y) / (phaseAdvance p lag).y⟩ := by
  apply initial_phase_eq_inverse hu
  have h := later_sample p s first lag
  have hx : (evolve p s first).phase.x = x := samples.1
  rw [samples.2, hx] at h
  exact vec_ext hx (realized_cross_coordinate hb h)

private theorem phase_samples_exist_iff_unit_vector (p : Params)
    (hu : p.phaseRotA * p.phaseRotA + p.phaseRotB * p.phaseRotB = 1)
    (r : Readout) (hr1 : radiusMin ≤ r.radius) (hr2 : r.radius ≤ radiusMax)
    (hm1 : massMin ≤ r.mass) (hm2 : r.mass ≤ massMax)
    (first lag : Nat) (x y : Rat) :
    (∃ s : State, Valid s ∧ readout s = r ∧ PhaseSamples p s first lag x y) ↔
      ∃ w : Vec, normSq w = 1 ∧ w.x = x ∧
        y = (phaseAdvance p lag).x * w.x - (phaseAdvance p lag).y * w.y := by
  constructor
  · rintro ⟨s, hs, _, samples⟩
    exact ⟨(evolve p s first).phase, observed_phase_unit hu hs.1 first,
      samples.1, samples.2.symm.trans (later_sample p s first lag)⟩
  · rintro ⟨w, hw, hx, hy⟩
    let s : State := ⟨r.tilt, rotPow p.phaseRotA (-p.phaseRotB) first w, r.radius, r.mass⟩
    have hphase : (evolve p s first).phase = w := by
      rw [evolve_phase]
      exact rotPow_cancel_inv hu first w
    have hs : Valid s := by
      change normSq (rotPow p.phaseRotA (-p.phaseRotB) first w) = 1 ∧ _
      exact ⟨(normSq_rotPow (inverse_rotation_unit hu) first w).trans hw, hr1, hr2, hm1, hm2⟩
    refine ⟨s, hs, by cases r; rfl, ?_, ?_⟩
    · unfold phaseProjection
      rw [hphase, hx]
    · rw [later_sample, hphase]
      exact hy.symm

/-- Exact feasibility for two samples at a specified valid readout. When the second
projection is independent, the reconstructed vector must have unit norm. When the
projections are dependent, their signed values must agree with the intervening
rotation and the first value must admit a rational unit-circle completion. -/
theorem phase_samples_feasible_iff (p : Params)
    (hu : p.phaseRotA * p.phaseRotA + p.phaseRotB * p.phaseRotB = 1)
    (r : Readout) (hr1 : radiusMin ≤ r.radius) (hr2 : r.radius ≤ radiusMax)
    (hm1 : massMin ≤ r.mass) (hm2 : r.mass ≤ massMax)
    (first lag : Nat) (x y : Rat) :
    (∃ s : State, Valid s ∧ readout s = r ∧ PhaseSamples p s first lag x y) ↔
      if (phaseAdvance p lag).y = 0 then
        y = (phaseAdvance p lag).x * x ∧ ∃ v : Rat, normSq ⟨x, v⟩ = 1
      else normSq ⟨x, ((phaseAdvance p lag).x * x - y) / (phaseAdvance p lag).y⟩ = 1 := by
  rw [phase_samples_exist_iff_unit_vector p hu r hr1 hr2 hm1 hm2]
  by_cases hb : (phaseAdvance p lag).y = 0
  · rw [ite_eq_left hb]
    constructor
    · rintro ⟨w, hunit, hx, hy⟩
      rw [hb, hx, zero_mul, sub_zero] at hy
      exact ⟨hy, w.y, by simpa only [normSq, hx] using hunit⟩
    · rintro ⟨hy, v, hunit⟩
      exact ⟨⟨x, v⟩, hunit, rfl, by simpa only [hb, zero_mul, sub_zero] using hy⟩
  · rw [ite_eq_right hb]
    constructor
    · rintro ⟨w, hunit, hx, hy⟩
      rw [hx] at hy
      have hv := realized_cross_coordinate hb hy
      simpa only [normSq, hx, hv] using hunit
    · intro hunit
      refine ⟨⟨x, ((phaseAdvance p lag).x * x - y) / (phaseAdvance p lag).y⟩,
        hunit, rfl, ?_⟩
      change y = (phaseAdvance p lag).x * x -
        (phaseAdvance p lag).y * (((phaseAdvance p lag).x * x - y) / (phaseAdvance p lag).y)
      field_simp [hb]; ring

/-- At a singular lag, once a rational unit completion is fixed, the two compatible
initial phases are its inverse rotation and the inverse rotation of its reflection. -/
theorem singular_phase_samples_fiber (p : Params) (s : State)
    (hu : p.phaseRotA * p.phaseRotA + p.phaseRotB * p.phaseRotB = 1)
    (first lag : Nat) (x v : Rat) (hb : (phaseAdvance p lag).y = 0)
    (hv : normSq ⟨x, v⟩ = 1) :
    (normSq s.phase = 1 ∧ PhaseSamples p s first lag x ((phaseAdvance p lag).x * x)) ↔
      s.phase = rotPow p.phaseRotA (-p.phaseRotB) first ⟨x, v⟩ ∨
        s.phase = rotPow p.phaseRotA (-p.phaseRotB) first ⟨x, -v⟩ := by
  constructor
  · rintro ⟨hs, samples⟩
    have hnorm := observed_phase_unit hu hs first
    have hx : (evolve p s first).phase.x = x := samples.1
    simp only [normSq, hx] at hnorm
    simp only [normSq] at hv
    have hproduct : ((evolve p s first).phase.y - v) * ((evolve p s first).phase.y + v) = 0 := by
      nlinarith only [hnorm, hv]
    rcases mul_eq_zero.mp hproduct with hd | hd
    · exact Or.inl (initial_phase_eq_inverse hu (vec_ext hx (sub_eq_zero.mp hd)))
    · exact Or.inr (initial_phase_eq_inverse hu (vec_ext hx (by linarith only [hd])))
  · have replay (q : Rat) (hunit : normSq ⟨x, q⟩ = 1)
        (hi : s.phase = rotPow p.phaseRotA (-p.phaseRotB) first ⟨x, q⟩) :
        normSq s.phase = 1 ∧ PhaseSamples p s first lag x ((phaseAdvance p lag).x * x) := by
      have ht : (evolve p s first).phase = ⟨x, q⟩ := by
        rw [evolve_phase, hi, rotPow_cancel_inv hu]
      refine ⟨by rw [hi, normSq_rotPow (inverse_rotation_unit hu), hunit], ?_, ?_⟩
      · unfold phaseProjection
        rw [ht]
      · rw [later_sample, ht, hb, zero_mul, sub_zero]
    rintro (hi | hi)
    · exact replay v hv hi
    · apply replay (-v) _ hi
      simp only [normSq] at hv ⊢
      nlinarith only [hv]

end

end LeanPool.PlanetYOrbitRegion
