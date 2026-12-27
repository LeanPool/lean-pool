/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DensitySigmaBeat.Basic
public import LeanPool.DensitySigmaBeat.Evolution

/-! # Attainment: explicit states and impulses attaining a
prescribed relative phasor at a prescribed step

Candidate model only. Claims only what Lean proves.

Attainment is by explicit construction, not by a limiting
argument. Back-rotating a chosen sector phasor through the
inverse turns gives initial data whose evolution lands exactly
on that phasor at the prescribed step. With sector `A` landing
on the unit phasor and sector `B` landing on a target `w`, the
relative phasor at that step is exactly `w`: alignment,
anti-phase, and every other relative phasor are attained at
every prescribed step. Attainment is not unique, it is
characterized exactly by the initial relative phasor, and a
single explicit impulse to sector `B` attains any target from
any initial state with unit sector-`A` power. -/

namespace LeanPool

namespace DensitySigmaBeat

public section

/-- Initial data back-rotated from chosen landing phasors:
sector `A` starts at the inverse rotation of `A` and sector
`B` at the inverse rotation of `B`, so after `t` steps the
sectors land exactly on `A` and `B`. -/
@[expose] def landingState (p : BeatParams) (t : Nat)
    (A B : Phasor) : BeatState :=
  ⟨rotatePow (-turnA p) t A, rotatePow (-turnB p) t B⟩

/-- Landing data evolves to exactly the chosen phasors at the
prescribed step. -/
theorem evolve_landingState (p : BeatParams) (t : Nat)
    (A B : Phasor) :
    evolve p (landingState p t A B) t = ⟨A, B⟩ := by
  apply state_ext
  · rw [evolve_a]
    change rotatePow (turnA p) t (rotatePow (-turnA p) t A) = A
    exact rotatePow_cancel_neg _ _ _
  · rw [evolve_b]
    change rotatePow (turnB p) t (rotatePow (-turnB p) t B) = B
    exact rotatePow_cancel_neg _ _ _

/-- The relative phasor of landing data at the prescribed step
is the relative phasor of the landing phasors. -/
theorem relative_evolve_landingState (p : BeatParams) (t : Nat)
    (A B : Phasor) :
    relative (evolve p (landingState p t A B) t)
      = mulPhasor B (conjPhasor A) := by
  rw [evolve_landingState]
  rfl

/-- Any prescribed relative phasor `w` is attained at any
prescribed step: land sector `A` on the unit phasor and
sector `B` on `w`. -/
theorem relative_attainment (p : BeatParams) (t : Nat)
    (w : Phasor) :
    ∃ s : BeatState, relative (evolve p s t) = w
      ∧ (evolve p s t).a = onePhasor
      ∧ (evolve p s t).b = w := by
  refine ⟨landingState p t onePhasor w, ?_, ?_, ?_⟩
  · rw [relative_evolve_landingState]
    apply phasor_ext <;> simp [mulPhasor, conjPhasor, onePhasor]
  · rw [evolve_landingState]
  · rw [evolve_landingState]

/-- Main result: alignment and anti-phase attainment. At any
prescribed step `t` and any prescribed relative magnitude
`r > 0`, explicit initial states attain relative phasor
exactly `⟨r, 0⟩` (in phase, interference power `(1 + r)^2`)
and exactly `⟨-r, 0⟩` (anti-phase, interference power
`(1 - r)^2`). The beat can be timed to land in phase or in
anti-phase on a chosen step, by construction. -/
theorem alignment_attainment (p : BeatParams) (t : Nat)
    {r : Rat} (hr : 0 < r) :
    ∃ s s' : BeatState,
      relative (evolve p s t) = ⟨r, 0⟩
      ∧ inPhase (relative (evolve p s t))
      ∧ sumPower (evolve p s t) = (1 + r) * (1 + r)
      ∧ relative (evolve p s' t) = ⟨-r, 0⟩
      ∧ antiPhase (relative (evolve p s' t))
      ∧ sumPower (evolve p s' t) = (1 - r) * (1 - r) := by
  obtain ⟨s, hsrel, hsa, hsb⟩ :=
    relative_attainment p t ⟨r, 0⟩
  obtain ⟨s', hs'rel, hs'a, hs'b⟩ :=
    relative_attainment p t ⟨-r, 0⟩
  refine ⟨s, s', hsrel, ?_, ?_, hs'rel, ?_, ?_⟩
  · rw [hsrel]; exact ⟨rfl, hr⟩
  · unfold sumPower sumPhasor normSq
    rw [hsa, hsb]
    simp [addPhasor, onePhasor]
  · rw [hs'rel]; exact ⟨rfl, by grind⟩
  · unfold sumPower sumPhasor normSq
    rw [hs'a, hs'b]
    simp [addPhasor, onePhasor]; grind

/-- Main result: attainment is not unique. Two genuinely
different initial states attain the same aligned relative
phasor `⟨r, 0⟩` at the same prescribed step: one lands sector
`A` on `⟨1, 0⟩` and sector `B` on `⟨r, 0⟩`, the other lands
them on `⟨0, 1⟩` and `⟨0, r⟩`. The relative phasor does not
determine the state. -/
theorem attainment_nonunique (p : BeatParams) (t : Nat)
    {r : Rat} (hr : 0 < r) :
    ∃ s₁ s₂ : BeatState, s₁ ≠ s₂
      ∧ relative (evolve p s₁ t) = ⟨r, 0⟩
      ∧ relative (evolve p s₂ t) = ⟨r, 0⟩ := by
  refine ⟨landingState p t ⟨1, 0⟩ ⟨r, 0⟩,
    landingState p t ⟨0, 1⟩ ⟨0, r⟩, ?_, ?_, ?_⟩
  · intro heq
    have h1 := congrArg (fun x => evolve p x t) heq
    rw [evolve_landingState, evolve_landingState] at h1
    have ha := congrArg BeatState.a h1
    have hre : (1 : Rat) = 0 := congrArg Phasor.re ha
    grind
  · rw [relative_evolve_landingState]
    apply phasor_ext <;> simp [mulPhasor, conjPhasor]
  · rw [relative_evolve_landingState]
    apply phasor_ext <;> simp [mulPhasor, conjPhasor]

/-- Main result: attainment characterized exactly. The evolved
relative phasor equals a target `w` at step `t` if and only
if the initial relative phasor is the back-rotated target
`rotatePow (-beatTurn p) t w`. No other initial relative
phasor attains `w` at that step, and that one always does. -/
theorem attainment_iff_initial {p : BeatParams}
    (hA : 0 < p.sigmaA) (hB : 0 < p.sigmaB) (s : BeatState)
    (w : Phasor) (t : Nat) :
    relative (evolve p s t) = w
      ↔ relative s = rotatePow (-beatTurn p) t w := by
  rw [relative_evolve_rotation hA hB]
  constructor
  · intro h
    have h1 := congrArg (rotatePow (-beatTurn p) t) h
    rwa [rotatePow_neg_cancel] at h1
  · intro h
    rw [h, rotatePow_cancel_neg]

/-- Alignment at step `t` holds exactly for the back-rotated
aligned relative phasor. -/
theorem alignment_iff_initial {p : BeatParams}
    (hA : 0 < p.sigmaA) (hB : 0 < p.sigmaB) (s : BeatState)
    (r : Rat) (t : Nat) :
    relative (evolve p s t) = ⟨r, 0⟩
      ↔ relative s = rotatePow (-beatTurn p) t ⟨r, 0⟩ :=
  attainment_iff_initial hA hB s ⟨r, 0⟩ t

/-- Anti-phase at step `t` holds exactly for the back-rotated
anti-phase relative phasor. -/
theorem antiphase_iff_initial {p : BeatParams}
    (hA : 0 < p.sigmaA) (hB : 0 < p.sigmaB) (s : BeatState)
    (r : Rat) (t : Nat) :
    relative (evolve p s t) = ⟨-r, 0⟩
      ↔ relative s = rotatePow (-beatTurn p) t ⟨-r, 0⟩ :=
  attainment_iff_initial hA hB s ⟨-r, 0⟩ t

/-- The explicit impulse to sector `B` that attains target
relative phasor `w` at step `t` from state `s`: back-rotate
the required landing phasor `w * (evolved sector A)` and
subtract the current sector `B`. -/
@[expose] def impulseDelta (p : BeatParams) (s : BeatState)
    (w : Phasor) (t : Nat) : Phasor :=
  subPhasor
    (rotatePow (-turnB p) t
      (mulPhasor w (rotatePow (turnA p) t s.a))) s.b

/-- Main result: impulse attainment. From any initial state
with unit sector-`A` power, the single explicit impulse
`impulseDelta p s w t` added to sector `B` attains relative
phasor exactly `w` at the prescribed step `t`, with sector
`B` landing exactly on `w` times the evolved sector `A`. -/
theorem impulse_attainment (p : BeatParams) (s : BeatState)
    (hs : normSq s.a = 1) (w : Phasor) (t : Nat) :
    ∃ delta : Phasor, delta = impulseDelta p s w t
      ∧ (evolve p ⟨s.a, addPhasor s.b delta⟩ t).b
          = mulPhasor w (rotatePow (turnA p) t s.a)
      ∧ relative (evolve p ⟨s.a, addPhasor s.b delta⟩ t) = w := by
  refine ⟨impulseDelta p s w t, rfl, ?_, ?_⟩
  · rw [evolve_b]
    change rotatePow (turnB p) t
        (addPhasor s.b (impulseDelta p s w t)) = _
    unfold impulseDelta
    rw [add_sub_cancel, rotatePow_cancel_neg]
  · have hb : (evolve p ⟨s.a,
        addPhasor s.b (impulseDelta p s w t)⟩ t).b
        = mulPhasor w (rotatePow (turnA p) t s.a) := by
      rw [evolve_b]
      change rotatePow (turnB p) t
          (addPhasor s.b (impulseDelta p s w t)) = _
      unfold impulseDelta
      rw [add_sub_cancel, rotatePow_cancel_neg]
    have ha : (evolve p ⟨s.a,
        addPhasor s.b (impulseDelta p s w t)⟩ t).a
        = rotatePow (turnA p) t s.a := evolve_a p _ t
    unfold relative
    rw [hb, ha, mulPhasor_assoc, mulPhasor_conj_self,
      rotatePow_normSq, hs]
    apply phasor_ext <;> simp [mulPhasor]

/-- Impulse attainment of alignment: from unit sector-`A`
power, an explicit impulse lands the sectors in phase with
relative phasor `⟨r, 0⟩` at any prescribed step. -/
theorem impulse_alignment_attainment (p : BeatParams)
    (s : BeatState) (hs : normSq s.a = 1) (r : Rat) (t : Nat) :
    ∃ delta : Phasor, delta = impulseDelta p s ⟨r, 0⟩ t
      ∧ relative (evolve p ⟨s.a, addPhasor s.b delta⟩ t)
          = ⟨r, 0⟩ := by
  obtain ⟨delta, hdelta, -, hrel⟩ :=
    impulse_attainment p s hs ⟨r, 0⟩ t
  exact ⟨delta, hdelta, hrel⟩

/-- The impulse needed is zero exactly when sector `B` already
sits at the back-rotated landing phasor: no impulse is needed
for a target the unperturbed evolution already attains. -/
theorem impulseDelta_eq_zero_iff (p : BeatParams)
    (s : BeatState) (w : Phasor) (t : Nat) :
    impulseDelta p s w t = zeroPhasor
      ↔ s.b = rotatePow (-turnB p) t
          (mulPhasor w (rotatePow (turnA p) t s.a)) := by
  unfold impulseDelta
  constructor
  · intro h
    have hre := congrArg Phasor.re h
    have him := congrArg Phasor.im h
    simp [subPhasor, zeroPhasor] at hre him
    apply phasor_ext <;> grind
  · intro h
    rw [← h]
    exact subPhasor_self _

end

end DensitySigmaBeat

end LeanPool
