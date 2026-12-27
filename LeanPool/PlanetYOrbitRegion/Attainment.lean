/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PlanetYOrbitRegion.Obstruction

/-!
# Attainment of the orbit region

Candidate only. No discovery claim. Claims only
what Lean proves.

The obstruction says no point is named. This
module says what is attained instead: the whole
ring. Every unit phase direction, at every radius
and mass in the declared window and every tilt, is
the coordinate of a valid state with the prescribed
exact readout. The attained coordinates at the
forced plane are exactly the annulus of squared
lengths between the squared window ends. And any
target direction is attained at any prescribed
time by an explicit initial phase, with the readout
trajectory unchanged. The defensible prediction is
the region, attained in full; a point inside it is
not selected by the warp.
-/

namespace LeanPool.PlanetYOrbitRegion

public section

/-- Main 7. Ring attainment: every unit phase
direction, at every radius and mass in the declared
window and at every tilt, is attained as the
coordinate of a valid state whose exact readout is
the prescribed tilt, radius, and mass. The search
region at fixed readout is the whole ring, not an
arc: no longitude is excluded by the warp. -/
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
square of some radius in the declared window. The
defensible prediction is exactly this annulus in
the orbital-plane chart: every direction at every
window radius, and nothing outside the window
radii. -/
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
    have hr0 : r ≠ 0 := by
      unfold radiusMin at hr1
      grind
    refine ⟨⟨p.forced, ⟨v.x / r, v.y / r⟩, r, massMax⟩,
      ⟨?_, hr1, hr2, ?_, ?_⟩, rfl, ?_⟩
    · show normSq ⟨v.x / r, v.y / r⟩ = 1
      unfold normSq at hnorm ⊢
      simp only []
      grind
    · simp [massMin, massMax]; grind
    · simp [massMax]
    · show vecScale r ⟨v.x / r, v.y / r⟩ = v
      apply vec_ext <;> simp [vecScale] <;> grind

/-- Main 9. Driven coordinate attainment: any
target unit direction, at any prescribed time, is
attained as the evolved coordinate of an explicit
valid initial state with prescribed tilt, radius,
and mass, under unit phase rotation. The initial
phase is the target un-rotated by the prescribed
steps. Every point of the ring is reachable at
every time with the same readout trajectory, so
waiting does not select a coordinate either. -/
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
  · show normSq (rotPow p.phaseRotA (-p.phaseRotB)
        t u) = 1
    have hunit' : p.phaseRotA * p.phaseRotA +
        (-p.phaseRotB) * (-p.phaseRotB) = 1 := by grind
    rw [normSq_rotPow hunit', hu]
  · unfold coordinate
    rw [evolve_radius, evolve_phase]
    show vecScale r (rotPow p.phaseRotA p.phaseRotB t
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
started there or retention is zero with a step run.
The plane settles toward the forced plane without
naming a phase at any stage. -/
theorem tilt_attainment_only_from_forced
    {p : Params}
    (htilt : p.tiltRotA * p.tiltRotA +
      p.tiltRotB * p.tiltRotB = 1)
    {s : State} {t : Nat}
    (h : (evolve p s t).tilt = p.forced) :
    s.tilt = p.forced ∨ (p.retention = 0 ∧ 0 < t) := by
  have hdev : deviation p (evolve p s t) = vecZero := by
    unfold deviation
    rw [h, vecSub_self]
  rw [evolve_deviation] at hdev
  by_cases hr : p.retention = 0
  · by_cases ht : 0 < t
    · exact Or.inr ⟨hr, ht⟩
    · left
      have ht0 : t = 0 := by omega
      subst ht0
      rw [evolve_zero] at h
      exact h
  · left
    have hpow : powR p.retention t ≠ 0 :=
      powR_ne_zero hr t
    have hrot : rotPow p.tiltRotA p.tiltRotB t
        (deviation p s) = vecZero := by
      by_cases hne : rotPow p.tiltRotA p.tiltRotB t
          (deviation p s) = vecZero
      · exact hne
      exfalso
      have hnorm := normSq_rotPow htilt t (deviation p s)
      have hscale : normSq (vecScale
          (powR p.retention t)
          (rotPow p.tiltRotA p.tiltRotB t
            (deviation p s))) = 0 := by
        rw [hdev, normSq_zero]
      rw [normSq_scale] at hscale
      rcases Rat.mul_eq_zero.mp hscale with h1 | h1
      · exact hpow (eq_zero_of_sq_eq_zero h1)
      · exact hne (normSq_eq_zero_iff.mp h1)
    have hdev0 : deviation p s = vecZero := by
      have h2 := congrArg
        (rotPow p.tiltRotA (-p.tiltRotB) t) hrot
      rw [rotPow_inv_cancel htilt] at h2
      rw [rotPow_zero_vec] at h2
      exact h2
    unfold deviation at hdev0
    have hx : s.tilt.x - p.forced.x = 0 := by
      have := congrArg Vec.x hdev0
      simpa [vecSub, vecZero] using this
    have hy : s.tilt.y - p.forced.y = 0 := by
      have := congrArg Vec.y hdev0
      simpa [vecSub, vecZero] using this
    apply vec_ext <;> grind

end

end LeanPool.PlanetYOrbitRegion
