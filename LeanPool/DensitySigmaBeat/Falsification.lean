/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DensitySigmaBeat.Attainment
public import LeanPool.DensitySigmaBeat.Basic
public import LeanPool.DensitySigmaBeat.BeatTiming
public import LeanPool.DensitySigmaBeat.Evolution

/-! # Falsification: sharp kill criteria and the capstone

Candidate model only. Claims only what Lean proves.

The thresholds here are exact if-and-only-if statements, not
fits. Interference power after any number of steps lies on the
exact envelope `(sumPower - totalPower)^2 + (2 * cross)^2
= 4 * (sector A power) * (sector B power)`, so it can reach
the envelope edge only at zero cross product, in phase or
anti-phase. A narrower sector `B` with positive step duration
cannot give a backward or zero beat, the first step moves the
relative phasor to the leading side, and no power drifts.
A measured violation of any of these kills a stated model
assumption (width-driven turns, the specified step, sector
power accounting), because there is no fitted parameter to
adjust: the widths and step duration are declared inputs and
every threshold is read off them exactly. -/

namespace LeanPool

namespace DensitySigmaBeat

public section

/-- Main result: exact interference envelope for evolved
states. After any number of steps, sum and difference powers
are total power plus or minus twice the real part of the
evolved relative phasor; the squared deviation from total
power plus four times the squared cross product is exactly
four times the product of the initial sector powers; the
deviation is therefore bounded by that product, with equality
exactly when the evolved cross product is zero. Interference
outside this envelope is impossible. -/
theorem interference_power_exact_bounds (p : BeatParams)
    (s : BeatState) (t : Nat) :
    sumPower (evolve p s t)
        = totalPower s + 2 * (relative (evolve p s t)).re
      ∧ diffPower (evolve p s t)
          = totalPower s - 2 * (relative (evolve p s t)).re
      ∧ (sumPower (evolve p s t) - totalPower s)
            * (sumPower (evolve p s t) - totalPower s)
          + (2 * cross (evolve p s t).a (evolve p s t).b)
            * (2 * cross (evolve p s t).a (evolve p s t).b)
          = 4 * (normSq s.a * normSq s.b)
      ∧ (sumPower (evolve p s t) - totalPower s)
            * (sumPower (evolve p s t) - totalPower s)
          ≤ 4 * (normSq s.a * normSq s.b)
      ∧ ((sumPower (evolve p s t) - totalPower s)
            * (sumPower (evolve p s t) - totalPower s)
          = 4 * (normSq s.a * normSq s.b)
        ↔ cross (evolve p s t).a (evolve p s t).b = 0) := by
  have htotal := (sector_power_evolve_preserved p s t).2.2.2
  have hsum : sumPower (evolve p s t)
      = totalPower s + 2 * (relative (evolve p s t)).re := by
    rw [sumPower_eq, htotal]
  have hdiff : diffPower (evolve p s t)
      = totalPower s - 2 * (relative (evolve p s t)).re := by
    rw [diffPower_eq, htotal]
  have hrelpower : normSq (relative (evolve p s t))
      = normSq s.a * normSq s.b := by
    rw [relative_normSq,
      (sector_power_evolve_preserved p s t).1,
      (sector_power_evolve_preserved p s t).2.1]
  have hcross : cross (evolve p s t).a (evolve p s t).b
      = (relative (evolve p s t)).im := by
    rw [relative_im]
  have hid : (sumPower (evolve p s t) - totalPower s)
        * (sumPower (evolve p s t) - totalPower s)
      + (2 * cross (evolve p s t).a (evolve p s t).b)
        * (2 * cross (evolve p s t).a (evolve p s t).b)
      = 4 * (normSq s.a * normSq s.b) := by
    rw [hsum, hcross]
    have hnorm : (relative (evolve p s t)).re
          * (relative (evolve p s t)).re
        + (relative (evolve p s t)).im
          * (relative (evolve p s t)).im
        = normSq s.a * normSq s.b := hrelpower
    grind
  refine ⟨hsum, hdiff, hid, ?_, ?_⟩
  · have hsq := sq_nonneg
      (2 * cross (evolve p s t).a (evolve p s t).b)
    grind
  · constructor
    · intro heq
      have hsq : (2 * cross (evolve p s t).a (evolve p s t).b)
          * (2 * cross (evolve p s t).a (evolve p s t).b) = 0 := by
        grind
      have h2 := sq_eq_zero hsq
      grind
    · intro hcross0
      rw [hcross0] at hid
      grind

/-- Interference power never exceeds total power plus twice
the relative magnitude squared-root-free bound in squared
form, and sum plus difference power is exactly twice total
power at every step: interference moves power between
channels, it does not create it. -/
theorem sumPower_add_diffPower_evolve (p : BeatParams)
    (s : BeatState) (t : Nat) :
    sumPower (evolve p s t) + diffPower (evolve p s t)
      = 2 * totalPower s := by
  rw [sumPower_add_diffPower,
    (sector_power_evolve_preserved p s t).2.2.2]

/-- Main result: wrong-sign beat and drift are impossible.
With positive widths, sector `B` narrower than sector `A`,
and positive step duration, the beat turn and its sine are
strictly positive; the first step moves a nonzero relative
phasor strictly to the leading side; and sector, relative,
and total powers are exactly preserved at every step. A
backward beat, a stationary relative phasor, or power drift
under these hypotheses falsifies the model assumptions. -/
theorem falsification_wrong_sign_no_drift {p : BeatParams}
    (hA : 0 < p.sigmaA) (hB : 0 < p.sigmaB)
    (h : p.sigmaB < p.sigmaA) (hdt : 0 < p.dt)
    (s : BeatState) (hs : relative s ≠ zeroPhasor) :
    0 < beatTurn p
      ∧ 0 < sinTurn (beatTurn p)
      ∧ ¬ beatTurn p ≤ 0
      ∧ 0 < cross (relative s) (relative (evolve p s 1))
      ∧ ∀ t : Nat, normSq (evolve p s t).a = normSq s.a
          ∧ normSq (evolve p s t).b = normSq s.b
          ∧ normSq (relative (evolve p s t))
              = normSq (relative s)
          ∧ totalPower (evolve p s t) = totalPower s := by
  have hbeat := beatTurn_pos_of_narrower hA hB h hdt
  have hsin := sinTurn_beatTurn_pos_of_narrower hA hB h hdt
  have hcross : 0 < cross (relative s)
      (relative (evolve p s 1)) := by
    have hrel1 : relative (evolve p s 1)
        = rotateBy (beatTurn p) (relative s) := by
      rw [relative_evolve_rotation hA hB]
      rfl
    rw [hrel1, cross_rotate_self]
    exact Rat.mul_pos hsin (normSq_pos_of_ne hs)
  exact ⟨hbeat, hsin, by grind, hcross,
    fun t => sector_power_evolve_preserved p s t⟩

/-- A backward beat is impossible for a narrower sector `B`,
stated directly as the kill criterion. -/
theorem not_beatTurn_nonpos_of_narrower {p : BeatParams}
    (hA : 0 < p.sigmaA) (hB : 0 < p.sigmaB)
    (h : p.sigmaB < p.sigmaA) (hdt : 0 < p.dt) :
    ¬ beatTurn p ≤ 0 := by
  have := beatTurn_pos_of_narrower hA hB h hdt
  grind

/-- Concrete witness, computed exactly: widths `2` and `1`,
step duration `2`, both sectors starting at `⟨1, 0⟩`. After
one step the relative phasor is `⟨4 / 5, 3 / 5⟩` and the
interference power is `18 / 5`, below the aligned value `4`
and above the total power `2`. -/
theorem concrete_witness :
    relative (evolve ⟨2, 1, 2⟩ ⟨⟨1, 0⟩, ⟨1, 0⟩⟩ 1)
        = ⟨4 / 5, 3 / 5⟩
      ∧ sumPower (evolve ⟨2, 1, 2⟩ ⟨⟨1, 0⟩, ⟨1, 0⟩⟩ 1)
          = 18 / 5 := by
  have hA : (0 : Rat) < 2 := by grind
  have hB : (0 : Rat) < 1 := by grind
  have hrel : relative (evolve ⟨2, 1, 2⟩ ⟨⟨1, 0⟩, ⟨1, 0⟩⟩ 1)
      = ⟨4 / 5, 3 / 5⟩ := by
    rw [relative_evolve_rotation hA hB,
      beatTurn_concrete_third.1]
    change rotateBy (1 / 3) (relative ⟨⟨1, 0⟩, ⟨1, 0⟩⟩) = _
    have hrel0 : relative (⟨⟨1, 0⟩, ⟨1, 0⟩⟩ : BeatState)
        = ⟨1, 0⟩ := by
      apply phasor_ext <;> simp [relative, mulPhasor, conjPhasor]
    rw [hrel0]
    apply phasor_ext <;>
      simp [rotateBy, mulPhasor, unitTurn, cosTurn, sinTurn] <;>
      grind
  refine ⟨hrel, ?_⟩
  have htotal : totalPower (evolve ⟨2, 1, 2⟩ ⟨⟨1, 0⟩, ⟨1, 0⟩⟩ 1)
      = 2 := by
    rw [(sector_power_evolve_preserved ⟨2, 1, 2⟩
      ⟨⟨1, 0⟩, ⟨1, 0⟩⟩ 1).2.2.2]
    unfold totalPower normSq; grind
  rw [sumPower_eq, htotal, hrel]
  grind

/-- Main result: capstone. For positive widths with sector
`B` narrower than sector `A` and positive step duration, the
relative phasor evolves by the beat rotation, all powers are
preserved, the beat runs forward, alignment at any prescribed
step and magnitude is attained by explicit initial data, the
width sits exactly on its own beat threshold, and the
concrete quarter-beat parameters `⟨2, 1 / 3, 2⟩` have beat
turn `1`. Candidate model only; the widths and step duration
are declared inputs, sigma is not derived, and no physical
realization is claimed. -/
theorem capstone_density_sigma_beat {p : BeatParams}
    (hA : 0 < p.sigmaA) (hB : 0 < p.sigmaB)
    (h : p.sigmaB < p.sigmaA) (hdt : 0 < p.dt)
    (s : BeatState) (t : Nat) {r : Rat} (hr : 0 < r) :
    relative (evolve p s t)
        = rotatePow (beatTurn p) t (relative s)
      ∧ normSq (evolve p s t).a = normSq s.a
      ∧ normSq (evolve p s t).b = normSq s.b
      ∧ normSq (relative (evolve p s t)) = normSq (relative s)
      ∧ 0 < beatTurn p
      ∧ (∃ s' : BeatState, relative (evolve p s' t) = ⟨r, 0⟩
          ∧ inPhase (relative (evolve p s' t)))
      ∧ p.sigmaB ≤ p.dt * (2 * p.sigmaA - beatTurn p * p.dt)
          / (2 * (p.dt + 2 * beatTurn p * p.sigmaA))
      ∧ beatTurn ⟨2, 1 / 3, 2⟩ = 1 := by
  have hbeat := beatTurn_pos_of_narrower hA hB h hdt
  have hpowers := sector_power_evolve_preserved p s t
  obtain ⟨s', -, hrel, hin, -, -, -, -⟩ :=
    alignment_attainment p t hr
  have hq : 0 < p.dt + 2 * beatTurn p * p.sigmaA := by
    have hprod := Rat.mul_pos hbeat hA
    grind
  have hthreshold : p.sigmaB
      ≤ p.dt * (2 * p.sigmaA - beatTurn p * p.dt)
        / (2 * (p.dt + 2 * beatTurn p * p.sigmaA)) :=
    (beat_threshold_iff (beatTurn p) hA hB hdt hq).mp
      (by grind)
  exact ⟨relative_evolve_rotation hA hB s t, hpowers.1,
    hpowers.2.1, hpowers.2.2.1, hbeat, ⟨s', hrel, hin⟩,
    hthreshold, beatTurn_concrete_quarter⟩

end

end DensitySigmaBeat

end LeanPool
