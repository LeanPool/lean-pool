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
that is at least the square of `radiusMin` in the
orbital-plane chart. Any additional datum used with
the readout to determine a coordinate must separate
antipodal alternatives.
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
    coordinate witnessState = ⟨radiusMin, 0⟩ := by
  apply vec_ext <;>
    simp [coordinate, witnessState, vecScale]

theorem coordinate_antipode_witnessState :
    coordinate (antipode witnessState) = ⟨-radiusMin, 0⟩ := by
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
  have hmin := radiusMin_pos
  change radiusMin = -radiusMin at hx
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
the square of `radiusMin` from the prediction. -/
theorem predictor_minimax_lower_bound :
    ∀ (s : State) (_hs : Valid s) (p : Vec),
      (radiusMin * radiusMin ≤ distSq p (coordinate s) ∨
        radiusMin * radiusMin ≤
          distSq p (coordinate (antipode s))) ∧
        readout (antipode s) = readout s ∧
        Valid (antipode s) := by
  intro s hs p
  have hlower := hs.2.1
  have hmin := Rat.le_of_lt radiusMin_pos
  have hr := Rat.le_trans hmin hlower
  have hbound := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hlower hmin)
    (Rat.mul_le_mul_of_nonneg_right hlower hr)
  refine ⟨?_, readout_antipode s, antipode_valid hs⟩
  rcases predictor_misses_antipode hs p with h | h
  · exact Or.inl (Rat.le_trans hbound h)
  · exact Or.inr (Rat.le_trans hbound h)

/-- Main 10. Window non-identifiability from the
warp alone: at the same tilt and phase, the two
declared window corners, radius `100` AU with mass
`0.06` Earth masses and radius `200` AU with mass
`1` Earth mass, are both valid, have the same
warp-only readout, and have coordinates at squared
distance equal to the square of the difference of
the two radii. Radius and mass are
window quantities in the known record, not point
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
            (radiusMax - radiusMin) ^ 2 := by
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
        (vecScale radiusMax phase) = (radiusMax - radiusMin) ^ 2
    have hdiff : vecSub (vecScale radiusMin phase)
        (vecScale radiusMax phase) = vecScale (radiusMin - radiusMax) phase := by
      apply vec_ext <;> simp [vecSub, vecScale] <;> grind
    unfold distSq
    rw [hdiff, normSq_scale, hphase, Rat.pow_succ, Rat.pow_one]
    grind

/-- Main 11. A phase-resolving datum is necessary:
if an extra datum `g`, together with the exact
readout, determines the coordinate on valid states,
then `g` separates every valid state from its
antipode. A function of tilt gives the same value
at both alternatives. -/
theorem phase_resolving_datum_necessary :
    ∀ {α : Type} (g : State → α),
      (∀ s q : State, Valid s → Valid q →
        readout s = readout q → g s = g q →
        coordinate s = coordinate q) →
      ∀ s : State, Valid s → g s ≠ g (antipode s) := by
  intro α g hg s hs hgeq
  have hr : 0 < s.radius := by
    have hlower := hs.2.1
    have hmin := radiusMin_pos
    grind
  have hcoord := hg s (antipode s) hs
    (antipode_valid hs) (readout_antipode s).symm hgeq
  have hzero := distSq_eq_zero_iff.mpr hcoord
  rw [coordinate_antipode, distSq_neg_self, normSq_coordinate hs] at hzero
  have hpositive := Rat.mul_pos (by decide : (0 : Rat) < 4) (Rat.mul_pos hr hr)
  grind

end

end LeanPool.PlanetYOrbitRegion
