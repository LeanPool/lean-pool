/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PlanetYOrbitRegion.Evolution

/-!
# The coordinate obstruction

Candidate only. No discovery claim. Claims only
what Lean proves.

The readout is generous: exact tilt, exact radius,
exact mass. The obstruction survives generosity.
The antipodal state has the same readout and the
opposite coordinate, so no function of the readout
returns the coordinate for every valid state, and
every point prediction is at squared distance at
least the squared radius from one of the two
antipodal alternatives. On the declared window
that is at least `100 * 100` square AU in the
orbital-plane chart. A coordinate claim therefore
needs a datum that separates antipodes: direct
detection astrometry is such a datum, a warp plane
is not.
-/

namespace LeanPool.PlanetYOrbitRegion

public section

/-- A concrete valid witness state at the declared
window corner: zero tilt chart value, phase along
the first basis axis, radius `100` AU, mass `1`
Earth mass. Used only to exhibit that valid states
exist; no coordinate is claimed for any real
planet. -/
@[expose] def witnessState : State :=
  ⟨vecZero, ⟨1, 0⟩, radiusMin, massMax⟩

theorem witnessState_valid : Valid witnessState := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [witnessState, normSq, radiusMin, radiusMax,
      massMin, massMax] <;> grind

theorem coordinate_witnessState :
    coordinate witnessState = ⟨100, 0⟩ := by
  apply vec_ext <;>
    simp [coordinate, witnessState, vecScale, radiusMin]

theorem coordinate_antipode_witnessState :
    coordinate (antipode witnessState) = ⟨-100, 0⟩ := by
  rw [coordinate_antipode, coordinate_witnessState]
  apply vec_ext <;> simp [vecNeg]

/-- Main 5. No coordinate predictor from the exact
readout exists: there is no function from readout
to coordinate that is correct on every valid
state. The antipodal pair has one readout and two
opposite coordinates, and the witness coordinate
is nonzero, so a single predicted value cannot be
both. This holds with exact tilt, radius, and mass
handed to the predictor; the warp record, which
gives less, cannot do better. -/
theorem no_coordinate_predictor_from_exact_readout :
    ¬ ∃ f : Readout → Vec,
      ∀ s : State, Valid s → f (readout s) =
        coordinate s := by
  rintro ⟨f, hf⟩
  have h1 := hf witnessState witnessState_valid
  have h2 := hf (antipode witnessState)
    (antipode_valid witnessState_valid)
  rw [readout_antipode] at h2
  rw [h1, coordinate_witnessState,
    coordinate_antipode_witnessState] at h2
  have hx := congrArg Vec.x h2
  simp at hx
  grind

/-- Squared-distance minimax identity form: for any
predicted point and any valid state, the squared
radius is at most the larger of the two squared
distances to the antipodal coordinates, stated as
the disjunction that one of them is at least the
squared radius. -/
theorem predictor_misses_antipode {s : State}
    (hs : Valid s) (p : Vec) :
    s.radius * s.radius ≤ distSq p (coordinate s) ∨
      s.radius * s.radius ≤
        distSq p (coordinate (antipode s)) := by
  rw [coordinate_antipode]
  have hsum := distSq_antipode_sum p (coordinate s)
  rw [normSq_coordinate hs] at hsum
  have hp := normSq_nonneg p
  by_cases h : s.radius * s.radius ≤
      distSq p (coordinate s)
  · exact Or.inl h
  · right
    grind

/-- Main 6. Predictor minimax lower bound on the
declared window: for every valid state and every
predicted point, one of the two antipodal
alternatives, both consistent with the same exact
readout, lies at squared distance at least
`100 * 100` from the prediction. A warp-only point
prediction is therefore guaranteed wrong by at
least the declared minimum radius, in squared
chart distance, on one of two indistinguishable
alternatives. The bound is derived from the
declared window end `100`; no number is added. -/
theorem predictor_minimax_lower_bound :
    ∀ (s : State) (_hs : Valid s) (p : Vec),
      (100 * 100 ≤ distSq p (coordinate s) ∨
        100 * 100 ≤
          distSq p (coordinate (antipode s))) ∧
        readout (antipode s) = readout s ∧
        Valid (antipode s) := by
  intro s hs p
  have hmiss := predictor_misses_antipode hs p
  have hsvalid := hs
  obtain ⟨-, hr1, -, -, -⟩ := hs
  have hbound : (100 : Rat) * 100 ≤
      s.radius * s.radius := by
    unfold radiusMin at hr1
    have h1 : (0 : Rat) ≤ s.radius - 100 := by grind
    have h2 : (0 : Rat) ≤ s.radius + 100 := by grind
    have hmul := Rat.mul_nonneg h1 h2
    grind
  refine ⟨?_, readout_antipode s, antipode_valid hsvalid⟩
  rcases hmiss with h | h
  · exact Or.inl (by grind)
  · exact Or.inr (by grind)

/-- Main 10. Window non-identifiability from the
warp alone: at the same tilt and phase, the two
declared window corners, radius `100` AU with mass
`0.06` Earth masses and radius `200` AU with mass
`1` Earth mass, are both valid, have the same
warp-only readout, and have coordinates at squared
distance exactly `100 * 100`. The phase equalities
`s.phase = phase` and `q.phase = phase` are
exported explicitly, so the shared phase is part of
the stated result, not an external step. Radius
and mass are window quantities in the known record, not point
quantities; the exact readout of Main 5 separates
these two, and phase still defeats it. -/
theorem window_nonidentifiability :
    ∀ (tilt phase : Vec) (_hphase : normSq phase = 1),
      ∃ s q : State,
        Valid s ∧ Valid q ∧
          s.tilt = tilt ∧ q.tilt = tilt ∧
          s.phase = phase ∧ q.phase = phase ∧
          warpOnly s = warpOnly q ∧
          s.radius = radiusMin ∧ q.radius = radiusMax ∧
          s.mass = massMin ∧ q.mass = massMax ∧
          distSq (coordinate s) (coordinate q) =
            100 * 100 := by
  intro tilt phase hphase
  refine ⟨⟨tilt, phase, radiusMin, massMin⟩,
    ⟨tilt, phase, radiusMax, massMax⟩, ?_, ?_, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · refine ⟨hphase, ?_, ?_, ?_, ?_⟩ <;>
      simp [radiusMin, radiusMax, massMin, massMax] <;>
      grind
  · refine ⟨hphase, ?_, ?_, ?_, ?_⟩ <;>
      simp [radiusMin, radiusMax, massMin, massMax] <;>
      grind
  · show distSq (vecScale radiusMin phase)
        (vecScale radiusMax phase) = 100 * 100
    have hdiff : vecSub (vecScale radiusMin phase)
        (vecScale radiusMax phase) =
        vecScale (-100) phase := by
      apply vec_ext <;>
        simp [vecSub, vecScale, radiusMin, radiusMax] <;>
        grind
    unfold distSq
    rw [hdiff, normSq_scale, hphase]
    grind

/-- Main 11. A phase-resolving datum is necessary:
if an extra datum `g`, together with the exact
readout, determines the coordinate on valid states,
then `g` separates every valid state from its
antipode. Direct detection astrometry can be such
a datum; any function of the warp plane cannot,
by Main 3. This is the exact extra ingredient a
defensible coordinate prediction needs. -/
theorem phase_resolving_datum_necessary :
    ∀ {α : Type} (g : State → α),
      (∀ s q : State, Valid s → Valid q →
        readout s = readout q → g s = g q →
        coordinate s = coordinate q) →
      ∀ s : State, Valid s → s.radius ≠ 0 →
        g s ≠ g (antipode s) := by
  intro α g hg s hs hr hgeq
  have hcoord := hg s (antipode s) hs
    (antipode_valid hs) (readout_antipode s).symm hgeq
  rw [coordinate_antipode] at hcoord
  have hnorm : normSq (coordinate s) =
      s.radius * s.radius := normSq_coordinate hs
  have hx := congrArg Vec.x hcoord
  have hy := congrArg Vec.y hcoord
  simp [coordinate, vecScale, vecNeg] at hx hy
  have hphase := hs.1
  unfold normSq at hphase
  by_cases hpx : s.phase.x = 0
  · have hpy : s.phase.y ≠ 0 := by
      intro h0
      rw [hpx, h0] at hphase
      simp at hphase
      grind
    have : s.radius = 0 := by
      have h2 : s.radius * s.phase.y = 0 := by grind
      rcases Rat.mul_eq_zero.mp h2 with h3 | h3
      · exact h3
      · exact absurd h3 hpy
    exact hr this
  · have h2 : s.radius * s.phase.x = 0 := by grind
    rcases Rat.mul_eq_zero.mp h2 with h3 | h3
    · exact hr h3
    · exact absurd h3 hpx

end

end LeanPool.PlanetYOrbitRegion
