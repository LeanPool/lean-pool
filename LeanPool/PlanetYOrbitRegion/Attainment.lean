/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PlanetYOrbitRegion.Obstruction
import Mathlib.Algebra.Order.Field.Rat

/-!
# Attainment of the orbit region

For each rational radius and mass in the declared window, every rational
unit phase direction occurs at the prescribed readout. At the forced tilt,
a rational chart vector is attained exactly when its squared norm is the
square of a rational radius in the window. Under a unit phase rotation, an
explicit inverse rotation of the initial phase attains any given rational
unit direction at a prescribed time.
-/

namespace LeanPool.PlanetYOrbitRegion

public section

/-- Main 7. Ring attainment: every unit phase
direction, at every radius and mass in the declared
window and at every tilt, is attained as the
coordinate of a valid state whose exact readout is
the prescribed tilt, radius, and mass. The search
region at fixed readout consists of all rational
points of that circle in the orbital-plane chart. -/
theorem ring_attainment :
    ∀ (tilt u : Vec) (_hu : normSq u = 1)
      (r m : Rat)
      (_hr1 : radiusMin ≤ r) (_hr2 : r ≤ radiusMax)
      (_hm1 : massMin ≤ m) (_hm2 : m ≤ massMax),
      ∃ s : State,
        Valid s ∧ readout s = ⟨tilt, r, m⟩ ∧
          coordinate s = vecScale r u := by
  intro tilt u hu r m hr1 hr2 hm1 hm2
  exact ⟨⟨tilt, u, r, m⟩, ⟨hu, hr1, hr2, hm1, hm2⟩,
    rfl, rfl⟩

/-- Main 8. Orbit region characterization: a vector
is the coordinate of a valid state on the forced
plane if and only if its squared length is the
square of some rational radius in the declared
window. The characterization applies to rational
vectors in the orbital-plane chart. -/
theorem orbit_region_characterization :
    ∀ (p : Params) (v : Vec),
      (∃ s : State, Valid s ∧ s.tilt = p.forced ∧
          coordinate s = v) ↔
        ∃ r : Rat, radiusMin ≤ r ∧ r ≤ radiusMax ∧
          normSq v = r * r := by
  intro p v
  constructor
  · rintro ⟨s, hs, -, hcoord⟩
    exact ⟨s.radius, hs.2.1, hs.2.2.1, by
      rw [← hcoord]; exact normSq_coordinate hs⟩
  · rintro ⟨r, hr1, hr2, hnorm⟩
    have hr0 := ne_of_gt (lt_of_lt_of_le radiusMin_pos hr1)
    refine ⟨⟨p.forced, ⟨v.x / r, v.y / r⟩, r, massMax⟩,
      ⟨?_, hr1, hr2, ?_, ?_⟩, rfl, ?_⟩
    · change normSq ⟨v.x / r, v.y / r⟩ = 1
      unfold normSq at hnorm ⊢
      simp only []
      grind
    · simp [massMin, massMax]; grind
    · simp [massMax]
    · change vecScale r ⟨v.x / r, v.y / r⟩ = v
      apply vec_ext <;> simp [vecScale] <;> grind

/-- Main 9. Driven coordinate attainment: any
target unit direction, at any prescribed time, is
attained as the evolved coordinate of an explicit
valid initial state with prescribed tilt, radius,
and mass, under unit phase rotation. The initial
phase is the target un-rotated by the prescribed
steps. Every rational point of the ring is reachable at
every time with the same readout trajectory. -/
theorem driven_coordinate_attainment :
    ∀ (p : Params)
      (_hphase : p.phaseRotA * p.phaseRotA +
        p.phaseRotB * p.phaseRotB = 1)
      (tilt u : Vec) (_hu : normSq u = 1)
      (r m : Rat)
      (_hr1 : radiusMin ≤ r) (_hr2 : r ≤ radiusMax)
      (_hm1 : massMin ≤ m) (_hm2 : m ≤ massMax)
      (t : Nat),
      ∃ s : State,
        Valid s ∧ s.tilt = tilt ∧ s.radius = r ∧
          s.mass = m ∧
          coordinate (evolve p s t) = vecScale r u ∧
          readout (evolve p s t) =
            readout (evolve p ⟨tilt, u, r, m⟩ t) := by
  intro p hphase tilt u hu r m hr1 hr2 hm1 hm2 t
  refine ⟨⟨tilt,
      rotPow p.phaseRotA (-p.phaseRotB) t u, r, m⟩,
    ⟨?_, hr1, hr2, hm1, hm2⟩, rfl, rfl, rfl, ?_, ?_⟩
  · change normSq (rotPow p.phaseRotA (-p.phaseRotB)
        t u) = 1
    have hunit' : p.phaseRotA * p.phaseRotA +
        (-p.phaseRotB) * (-p.phaseRotB) = 1 := by grind
    rw [normSq_rotPow hunit', hu]
  · unfold coordinate
    rw [evolve_radius, evolve_phase]
    change vecScale r (rotPow p.phaseRotA p.phaseRotB t
        (rotPow p.phaseRotA (-p.phaseRotB) t u)) =
      vecScale r u
    rw [rotPow_cancel_inv hphase]
  · exact readout_trajectory_phase_blind p
      ⟨tilt, rotPow p.phaseRotA (-p.phaseRotB) t u,
        r, m⟩
      ⟨tilt, u, r, m⟩ rfl rfl rfl t

/-- Tilt finite-time attainment, auxiliary: with
unit tilt precession the evolved tilt equals the
forced plane after `t` steps only if the state
started there or zero retention acted at a positive time. -/
theorem tilt_attainment_only_from_forced
    {p : Params}
    (htilt : p.tiltRotA * p.tiltRotA +
      p.tiltRotB * p.tiltRotB = 1)
    {s : State} {t : Nat}
    (h : (evolve p s t).tilt = p.forced) :
    s.tilt = p.forced ∨ (p.retention = 0 ∧ 0 < t) := by
  by_cases hreset : p.retention = 0 ∧ 0 < t
  · exact Or.inr hreset
  left
  have hpower : p.retention ^ t ≠ 0 := by
    by_cases hr : p.retention = 0
    · have ht := Nat.eq_zero_of_not_pos (fun ht => hreset ⟨hr, ht⟩)
      simp [ht]
    · exact pow_ne_zero t hr
  have hdev : deviation p (evolve p s t) = vecZero := by
    rw [deviation, h, vecSub_self]
  have hscale := congrArg normSq hdev
  rw [evolve_deviation, normSq_scale, normSq_rotPow htilt, normSq_zero] at hscale
  rcases Rat.mul_eq_zero.mp hscale with h | h
  · exact (hpower (eq_zero_of_sq_eq_zero h)).elim
  · exact distSq_eq_zero_iff.mp h

end

end LeanPool.PlanetYOrbitRegion
