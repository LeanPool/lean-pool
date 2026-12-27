/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DensitySigmaBeat.Basic

/-! # Evolution: the relative phasor rotates by the beat turn

Candidate model only. Claims only what Lean proves.

The step rotates sector `A` by `turnA` and sector `B` by
`turnB`. The headline is that the relative phasor
`b * conj a` is itself evolved by a single rotation, the beat
turn `(turnB - turnA) / (1 + turnA * turnB)`, at every step
and therefore through any number of steps. Sector powers, the
relative power, and the total power are preserved exactly;
the step and the whole evolution are invertible with explicit
inverses; superposition and scaling commute with evolution;
equal widths give no beat at all, the relative phasor frozen
while both sectors turn together. -/

namespace LeanPool

namespace DensitySigmaBeat

public section

/-! ## Iterated rotation of one phasor -/

/-- Zero iterated turns change nothing. -/
theorem rotatePow_zero (s : Rat) (z : Phasor) :
    rotatePow s 0 z = z := rfl

/-- One iterated turn is one rotation. -/
theorem rotatePow_one (s : Rat) (z : Phasor) :
    rotatePow s 1 z = rotateBy s z := rfl

/-- Iterated rotation preserves power at every step count. -/
theorem rotatePow_normSq (s : Rat) (t : Nat) (z : Phasor) :
    normSq (rotatePow s t z) = normSq z := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change normSq (rotateBy s (rotatePow s t z)) = normSq z
    rw [rotateBy_normSq, ih]

/-- Iterated rotation distributes over superposition. -/
theorem rotatePow_add (s : Rat) (t : Nat) (z w : Phasor) :
    rotatePow s t (addPhasor z w)
      = addPhasor (rotatePow s t z) (rotatePow s t w) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change rotateBy s (rotatePow s t (addPhasor z w)) = _
    rw [ih, rotateBy_add]
    rfl

/-- Iterated rotation commutes with scaling. -/
theorem rotatePow_scale (s c : Rat) (t : Nat) (z : Phasor) :
    rotatePow s t (scalePhasor c z)
      = scalePhasor c (rotatePow s t z) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change rotateBy s (rotatePow s t (scalePhasor c z)) = _
    rw [ih, rotateBy_scale]
    rfl

/-- Iterated rotation of the zero phasor stays zero. -/
theorem rotatePow_zeroPhasor (s : Rat) (t : Nat) :
    rotatePow s t zeroPhasor = zeroPhasor := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change rotateBy s (rotatePow s t zeroPhasor) = zeroPhasor
    rw [ih, rotateBy_zeroPhasor]

/-- A single rotation commutes with iterated rotation by any
other turn. -/
theorem rotateBy_rotatePow_comm (s u : Rat) (t : Nat)
    (z : Phasor) :
    rotateBy s (rotatePow u t z)
      = rotatePow u t (rotateBy s z) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change rotateBy s (rotateBy u (rotatePow u t z))
        = rotateBy u (rotatePow u t (rotateBy s z))
    rw [rotateBy_comm s u, ih]

/-- Iterated turns add: `m + n` turns is `m` turns after `n`
turns. -/
theorem rotatePow_add_count (s : Rat) (m n : Nat) (z : Phasor) :
    rotatePow s (m + n) z = rotatePow s m (rotatePow s n z) := by
  induction m with
  | zero => simp [rotatePow]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    change rotateBy s (rotatePow s (m + n) z) = _
    rw [ih]
    rfl

/-- Iterating the inverse turn undoes iterated rotation. -/
theorem rotatePow_neg_cancel (s : Rat) (t : Nat) (z : Phasor) :
    rotatePow (-s) t (rotatePow s t z) = z := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change rotateBy (-s) (rotatePow (-s) t
        (rotateBy s (rotatePow s t z))) = z
    rw [← rotateBy_rotatePow_comm, ih, rotateBy_neg_cancel]

/-- Iterating the turn undoes iterated inverse rotation. -/
theorem rotatePow_cancel_neg (s : Rat) (t : Nat) (z : Phasor) :
    rotatePow s t (rotatePow (-s) t z) = z := by
  have h := rotatePow_neg_cancel (-s) t z
  rwa [show - -s = s by grind] at h

/-- Iterated rotation is injective: equal outputs at any step
count come from equal inputs. Evolution loses no
information. -/
theorem rotatePow_injective (s : Rat) (t : Nat) {z w : Phasor}
    (h : rotatePow s t z = rotatePow s t w) : z = w := by
  have h1 := congrArg (rotatePow (-s) t) h
  rwa [rotatePow_neg_cancel, rotatePow_neg_cancel] at h1

/-! ## One step and iterated evolution of the two sectors -/

/-- Zero evolution steps change nothing. -/
theorem evolve_zero (p : BeatParams) (s : BeatState) :
    evolve p s 0 = s := rfl

/-- One evolution step is the step. -/
theorem evolve_one (p : BeatParams) (s : BeatState) :
    evolve p s 1 = stepState p s := rfl

/-- Sector `A` after `t` steps is its initial phasor rotated
`t` times by `turnA`. -/
theorem evolve_a (p : BeatParams) (s : BeatState) (t : Nat) :
    (evolve p s t).a = rotatePow (turnA p) t s.a := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change rotateBy (turnA p) (evolve p s t).a = _
    rw [ih]
    rfl

/-- Sector `B` after `t` steps is its initial phasor rotated
`t` times by `turnB`. -/
theorem evolve_b (p : BeatParams) (s : BeatState) (t : Nat) :
    (evolve p s t).b = rotatePow (turnB p) t s.b := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change rotateBy (turnB p) (evolve p s t).b = _
    rw [ih]
    rfl

/-- Evolution counts add: evolving `m + n` steps is evolving
`m` steps after `n` steps. -/
theorem evolve_add_count (p : BeatParams) (s : BeatState)
    (m n : Nat) :
    evolve p s (m + n) = evolve p (evolve p s n) m := by
  apply state_ext
  · rw [evolve_a, evolve_a, evolve_a, rotatePow_add_count]
  · rw [evolve_b, evolve_b, evolve_b, rotatePow_add_count]

/-- Evolution commutes with superposition of states. -/
theorem evolve_addState (p : BeatParams) (s u : BeatState)
    (t : Nat) :
    evolve p (addState s u) t
      = addState (evolve p s t) (evolve p u t) := by
  apply state_ext <;> simp only [addState]
  · rw [evolve_a, evolve_a, evolve_a, rotatePow_add]
  · rw [evolve_b, evolve_b, evolve_b, rotatePow_add]

/-- Evolution commutes with scaling a state. -/
theorem evolve_scaleState (p : BeatParams) (c : Rat)
    (s : BeatState) (t : Nat) :
    evolve p (scaleState c s) t = scaleState c (evolve p s t) := by
  apply state_ext <;> simp only [scaleState]
  · rw [evolve_a, evolve_a, rotatePow_scale]
  · rw [evolve_b, evolve_b, rotatePow_scale]

/-- The zero state evolves to itself: no contrast appears
from nothing. -/
theorem evolve_zeroState (p : BeatParams) (t : Nat) :
    evolve p zeroState t = zeroState := by
  apply state_ext
  · rw [evolve_a]; exact rotatePow_zeroPhasor _ _
  · rw [evolve_b]; exact rotatePow_zeroPhasor _ _

/-- Sector `A` power is preserved by one step. -/
theorem step_a_normSq (p : BeatParams) (s : BeatState) :
    normSq (stepState p s).a = normSq s.a :=
  rotateBy_normSq _ _

/-- Sector `B` power is preserved by one step. -/
theorem step_b_normSq (p : BeatParams) (s : BeatState) :
    normSq (stepState p s).b = normSq s.b :=
  rotateBy_normSq _ _

/-- Total power is preserved by one step. -/
theorem step_totalPower (p : BeatParams) (s : BeatState) :
    totalPower (stepState p s) = totalPower s := by
  unfold totalPower
  rw [step_a_normSq, step_b_normSq]

/-- Main result: sector powers, relative power, and total
power are preserved through any number of evolution steps,
for every initial state and every parameter choice. There is
no power drift in this dynamics, in either sector or in the
beat between them. -/
theorem sector_power_evolve_preserved (p : BeatParams)
    (s : BeatState) (t : Nat) :
    normSq (evolve p s t).a = normSq s.a
      ∧ normSq (evolve p s t).b = normSq s.b
      ∧ normSq (relative (evolve p s t)) = normSq (relative s)
      ∧ totalPower (evolve p s t) = totalPower s := by
  have ha : normSq (evolve p s t).a = normSq s.a := by
    rw [evolve_a, rotatePow_normSq]
  have hb : normSq (evolve p s t).b = normSq s.b := by
    rw [evolve_b, rotatePow_normSq]
  refine ⟨ha, hb, ?_, ?_⟩
  · rw [relative_normSq, relative_normSq, ha, hb]
  · unfold totalPower; rw [ha, hb]

/-- The inverse step undoes the step. -/
theorem invStep_step (p : BeatParams) (s : BeatState) :
    invStepState p (stepState p s) = s := by
  apply state_ext
  · change rotateBy (-turnA p) (rotateBy (turnA p) s.a) = s.a
    exact rotateBy_neg_cancel _ _
  · change rotateBy (-turnB p) (rotateBy (turnB p) s.b) = s.b
    exact rotateBy_neg_cancel _ _

/-- The step undoes the inverse step. -/
theorem step_invStep (p : BeatParams) (s : BeatState) :
    stepState p (invStepState p s) = s := by
  apply state_ext
  · change rotateBy (turnA p) (rotateBy (-turnA p) s.a) = s.a
    exact rotateBy_cancel_neg _ _
  · change rotateBy (turnB p) (rotateBy (-turnB p) s.b) = s.b
    exact rotateBy_cancel_neg _ _

/-- Main result: the step is invertible with the explicit
inverse step, both ways, with no parameter hypotheses.
Evolution loses no information. -/
theorem step_invertible (p : BeatParams) (s : BeatState) :
    invStepState p (stepState p s) = s
      ∧ stepState p (invStepState p s) = s :=
  ⟨invStep_step p s, step_invStep p s⟩

/-- The explicitly back-evolved state: each sector rotated
back through `t` inverse turns. -/
@[expose] def invEvolve (p : BeatParams) (s : BeatState)
    (t : Nat) : BeatState :=
  ⟨rotatePow (-turnA p) t s.a, rotatePow (-turnB p) t s.b⟩

/-- Back-evolution undoes evolution through any step count. -/
theorem invEvolve_evolve (p : BeatParams) (s : BeatState)
    (t : Nat) : invEvolve p (evolve p s t) t = s := by
  apply state_ext
  · change rotatePow (-turnA p) t (evolve p s t).a = s.a
    rw [evolve_a, rotatePow_neg_cancel]
  · change rotatePow (-turnB p) t (evolve p s t).b = s.b
    rw [evolve_b, rotatePow_neg_cancel]

/-- Evolution undoes back-evolution through any step count. -/
theorem evolve_invEvolve (p : BeatParams) (s : BeatState)
    (t : Nat) : evolve p (invEvolve p s t) t = s := by
  apply state_ext
  · rw [evolve_a]
    change rotatePow (turnA p) t (rotatePow (-turnA p) t s.a) = s.a
    exact rotatePow_cancel_neg _ _ _
  · rw [evolve_b]
    change rotatePow (turnB p) t (rotatePow (-turnB p) t s.b) = s.b
    exact rotatePow_cancel_neg _ _ _

/-- Evolution is injective at every step count: distinct
initial states never merge. -/
theorem evolve_injective (p : BeatParams) (t : Nat)
    {s u : BeatState} (h : evolve p s t = evolve p u t) :
    s = u := by
  have h1 := congrArg (fun x => invEvolve p x t) h
  rwa [invEvolve_evolve, invEvolve_evolve] at h1

/-! ## The relative phasor evolves by the beat turn -/

/-- One step rotates the relative phasor by exactly the beat
turn. This is the tangent-subtraction identity
`unitTurn turnB * conj (unitTurn turnA) = unitTurn beatTurn`
acting on `b * conj a`; positive widths keep the beat
denominator away from zero. -/
theorem relative_step {p : BeatParams} (hA : 0 < p.sigmaA)
    (hB : 0 < p.sigmaB) (s : BeatState) :
    relative (stepState p s)
      = rotateBy (beatTurn p) (relative s) := by
  have hden := beat_denom_ne hA hB
  have hunit := unitTurn_beat (turnA p) (turnB p) hden
  unfold relative stepState rotateBy beatTurn
  rw [conjPhasor_mul, mulPhasor_rearrange, hunit]

/-- Main result: through any number of steps, the relative
phasor is its initial value rotated `t` times by the beat
turn. The beat is a rotation of the relative phasor at a
fixed rate set by the two widths and the step duration; this
is the evolution every timing and attainment statement below
reads. -/
theorem relative_evolve_rotation {p : BeatParams}
    (hA : 0 < p.sigmaA) (hB : 0 < p.sigmaB) (s : BeatState)
    (t : Nat) :
    relative (evolve p s t)
      = rotatePow (beatTurn p) t (relative s) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change relative (stepState p (evolve p s t)) = _
    rw [relative_step hA hB, ih]
    rfl

/-- The dot product of the sectors after `t` steps is the real
part of the beat-rotated initial relative phasor. -/
theorem dot_evolve {p : BeatParams} (hA : 0 < p.sigmaA)
    (hB : 0 < p.sigmaB) (s : BeatState) (t : Nat) :
    dot (evolve p s t).a (evolve p s t).b
      = (rotatePow (beatTurn p) t (relative s)).re := by
  rw [← relative_re, relative_evolve_rotation hA hB]

/-- The cross product of the sectors after `t` steps is the
imaginary part of the beat-rotated initial relative phasor:
its sign says which sector is ahead after `t` steps. -/
theorem cross_evolve {p : BeatParams} (hA : 0 < p.sigmaA)
    (hB : 0 < p.sigmaB) (s : BeatState) (t : Nat) :
    cross (evolve p s t).a (evolve p s t).b
      = (rotatePow (beatTurn p) t (relative s)).im := by
  rw [← relative_im, relative_evolve_rotation hA hB]

/-- Interference power after `t` steps, read off the beat
rotation: total power plus twice the real part of the rotated
relative phasor. -/
theorem sumPower_evolve {p : BeatParams} (hA : 0 < p.sigmaA)
    (hB : 0 < p.sigmaB) (s : BeatState) (t : Nat) :
    sumPower (evolve p s t)
      = totalPower s
        + 2 * (rotatePow (beatTurn p) t (relative s)).re := by
  rw [sumPower_eq, relative_evolve_rotation hA hB,
    (sector_power_evolve_preserved p s t).2.2.2]

/-- Difference power after `t` steps, read off the beat
rotation. -/
theorem diffPower_evolve {p : BeatParams} (hA : 0 < p.sigmaA)
    (hB : 0 < p.sigmaB) (s : BeatState) (t : Nat) :
    diffPower (evolve p s t)
      = totalPower s
        - 2 * (rotatePow (beatTurn p) t (relative s)).re := by
  rw [diffPower_eq, relative_evolve_rotation hA hB,
    (sector_power_evolve_preserved p s t).2.2.2]

/-! ## Equal widths: no beat -/

/-- Equal widths give equal sector turns. -/
theorem turnA_eq_turnB_of_sigma_eq {p : BeatParams}
    (h : p.sigmaA = p.sigmaB) : turnA p = turnB p := by
  unfold turnA turnB; rw [h]

/-- Equal widths give beat turn zero. -/
theorem beatTurn_eq_zero_of_sigma_eq {p : BeatParams}
    (h : p.sigmaA = p.sigmaB) : beatTurn p = 0 := by
  unfold beatTurn
  rw [← turnA_eq_turnB_of_sigma_eq h]
  grind

/-- Main result: equal sector widths give no beat. The beat
turn is zero, the relative phasor is frozen at its initial
value through every step, and the interference and difference
powers are constant, even though both sectors keep turning
together. A beat requires a width difference. -/
theorem equal_width_no_beat {p : BeatParams} (hA : 0 < p.sigmaA)
    (hB : 0 < p.sigmaB) (h : p.sigmaA = p.sigmaB)
    (s : BeatState) (t : Nat) :
    beatTurn p = 0
      ∧ relative (evolve p s t) = relative s
      ∧ sumPower (evolve p s t) = sumPower s
      ∧ diffPower (evolve p s t) = diffPower s := by
  have hbeat := beatTurn_eq_zero_of_sigma_eq h
  have hrel : relative (evolve p s t) = relative s := by
    rw [relative_evolve_rotation hA hB, hbeat]
    induction t with
    | zero => rfl
    | succ t ih =>
      change rotateBy 0 (rotatePow 0 t (relative s)) = relative s
      rw [rotateBy_zero]; exact ih
  refine ⟨hbeat, hrel, ?_, ?_⟩
  · rw [sumPower_eq, sumPower_eq, hrel,
      (sector_power_evolve_preserved p s t).2.2.2]
  · rw [diffPower_eq, diffPower_eq, hrel,
      (sector_power_evolve_preserved p s t).2.2.2]

/-- A state is fixed by the step exactly when each sector is
either at zero contrast or has zero turn. With positive step
duration and finite positive widths both turns are nonzero,
so the only fixed state is the zero state; that case is the
next theorem. -/
theorem step_fixed_iff (p : BeatParams) (s : BeatState) :
    stepState p s = s
      ↔ (turnA p = 0 ∨ s.a = zeroPhasor)
        ∧ (turnB p = 0 ∨ s.b = zeroPhasor) := by
  constructor
  · intro h
    have ha : rotateBy (turnA p) s.a = s.a := by
      have := congrArg BeatState.a h; exact this
    have hb : rotateBy (turnB p) s.b = s.b := by
      have := congrArg BeatState.b h; exact this
    exact ⟨rotateBy_eq_self_iff.mp ha,
      rotateBy_eq_self_iff.mp hb⟩
  · rintro ⟨ha, hb⟩
    apply state_ext
    · change rotateBy (turnA p) s.a = s.a
      exact rotateBy_eq_self_iff.mpr ha
    · change rotateBy (turnB p) s.b = s.b
      exact rotateBy_eq_self_iff.mpr hb

/-- With positive widths and positive step duration, both
turns are positive, so no nonzero density contrast is
stationary: the only fixed state is the zero state. -/
theorem step_fixed_eq_zero {p : BeatParams} (hA : 0 < p.sigmaA)
    (hB : 0 < p.sigmaB) (hdt : 0 < p.dt) {s : BeatState}
    (h : stepState p s = s) : s = zeroState := by
  have htA : turnA p ≠ 0 := by
    unfold turnA
    have hpos : 0 < p.dt / (2 * p.sigmaA) :=
      div_pos_of_pos hdt (by grind)
    grind
  have htB : turnB p ≠ 0 := by
    unfold turnB
    have hpos : 0 < p.dt / (2 * p.sigmaB) :=
      div_pos_of_pos hdt (by grind)
    grind
  have hiff := (step_fixed_iff p s).mp h
  apply state_ext
  · change s.a = zeroPhasor
    rcases hiff.1 with h0 | h0
    · exact absurd h0 htA
    · exact h0
  · change s.b = zeroPhasor
    rcases hiff.2 with h0 | h0
    · exact absurd h0 htB
    · exact h0

end

end DensitySigmaBeat

end LeanPool
