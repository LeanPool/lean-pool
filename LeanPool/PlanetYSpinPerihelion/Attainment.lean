/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PlanetYSpinPerihelion.Evolution

/-!
# Attainment: everything withheld is attained

Candidate only. No discovery claim. Claims only
what Lean proves.

Obstruction alone could leave a loophole: perhaps
the alternatives that share a readout are exotic
states outside the preferred window. They are
not. Every perihelion in (0, a] is attained by a
valid state with the identical readout, in the
window whenever the base state is; every unit
spin axis is attained likewise; prograde and
retrograde spin rates of any size are attained
likewise. The attained sets are the full ranges
the definitions allow, because the record cuts
none of them down.

Perihelion fence, repeated where it bites:
attainment near perihelion zero shows the record
supplies no perihelion bound. It does not claim
a near-zero perihelion is physically viable.
Neptune scattering and any exterior-perihelion
requirement are extra physics the paper does not
quantify and this package does not model. The
simulation example (mass 0.1, semimajor axis 130
AU, perihelion 120 AU, inclination 10 degrees) is
one attained point among the whole interval,
illustrative input with derived eccentricity
1/13, not a measurement and not a constraint.
-/

namespace LeanPool.PlanetYSpinPerihelion

public section

/-! ## Perihelion and aphelion ranges -/

/-- Main 5. Perihelion and aphelion bounds: for a
valid state, perihelion lies in (0, a], aphelion
in [a, 2a), perihelion plus aphelion is exactly
2a, aphelion minus perihelion is exactly 2ae, and
perihelion equals the semimajor axis exactly in
the circular case. These are the ranges the
definitions allow; the record narrows neither. -/
theorem perihelion_aphelion_bounds :
    ∀ (s : State) (_hs : Valid s),
      0 < statePeri s ∧ statePeri s ≤ s.semi ∧
        s.semi ≤ stateAphe s ∧
        stateAphe s < 2 * s.semi ∧
        statePeri s + stateAphe s = 2 * s.semi ∧
        stateAphe s - statePeri s =
          2 * s.semi * s.ecc ∧
        (statePeri s = s.semi ↔ s.ecc = 0) := by
  intro s hs
  obtain ⟨-, ha, he0, he1, -⟩ := hs
  refine ⟨perihelion_pos ha he1,
    perihelion_le_semi (by grind) he0,
    semi_le_aphelion (by grind) he0,
    aphelion_lt_two_semi ha he1,
    perihelion_add_aphelion s.semi s.ecc,
    aphelion_sub_perihelion s.semi s.ecc,
    perihelion_eq_semi_iff (by grind)⟩

theorem statePeri_pos {s : State} (hs : Valid s) :
    0 < statePeri s :=
  (perihelion_aphelion_bounds s hs).1

theorem statePeri_le_semi {s : State}
    (hs : Valid s) : statePeri s ≤ s.semi :=
  (perihelion_aphelion_bounds s hs).2.1

/-- Main 6. Perihelion attainment over the whole
interval: for a valid state with semimajor axis
`a`, every `q` in (0, a] is the perihelion of a
valid state with the identical readout (and in
the preferred window whenever the base state is),
with aphelion exactly `2a - q`; in particular
perihelion arbitrarily close to zero and the
circular value `a` itself are both attained. The
simulation example is one such point: at
semimajor axis 130 AU, perihelion 120 AU is
attained at derived eccentricity 1/13, an
illustrative input, not a measurement. Attainment
near zero is a statement about the record giving
no perihelion bound, not a claim of physical
viability. -/
theorem perihelion_attainment_and_example :
    ∀ (s : State) (_hs : Valid s) (q : Rat)
      (_hq0 : 0 < q) (_hqa : q ≤ s.semi),
      ∃ t : State, Valid t ∧
        readout t = readout s ∧
        statePeri t = q ∧
        stateAphe t = 2 * s.semi - q ∧
        (InWindow s → InWindow t) ∧
        eccOfPeri exampleSemi examplePeri = 1 / 13 ∧
        perihelion exampleSemi (1 / 13) =
          examplePeri := by
  intro s hs q hq0 hqa
  have hs0 := hs
  obtain ⟨-, ha, -, -, -⟩ := hs0
  refine ⟨withEcc s (eccOfPeri s.semi q),
    valid_withEcc hs (eccOfPeri_nonneg ha hqa)
      (eccOfPeri_lt_one ha hq0),
    readout_withEcc s _,
    perihelion_eccOfPeri (a := s.semi) (q := q)
      (by grind),
    aphelion_eccOfPeri (a := s.semi) (q := q)
      (by grind),
    fun hwin => inWindow_withEcc hwin _,
    example_eccentricity.1, example_eccentricity.2⟩

theorem aphelion_attainment {s : State}
    (hs : Valid s) {bigQ : Rat}
    (h1 : s.semi ≤ bigQ) (h2 : bigQ < 2 * s.semi) :
    ∃ t : State, Valid t ∧
      readout t = readout s ∧ stateAphe t = bigQ := by
  have hs0 := hs
  obtain ⟨-, ha, -, -, -⟩ := hs0
  have hq0 : 0 < 2 * s.semi - bigQ := by grind
  have hqa : 2 * s.semi - bigQ ≤ s.semi := by grind
  obtain ⟨t, ht, hr, -, haph, -, -, -⟩ :=
    perihelion_attainment_and_example s hs
      (2 * s.semi - bigQ) hq0 hqa
  refine ⟨t, ht, hr, ?_⟩
  rw [haph]; grind

theorem ecc_attainment {s : State} (hs : Valid s)
    {e : Rat} (h0 : 0 ≤ e) (h1 : e < 1) :
    ∃ t : State, Valid t ∧
      readout t = readout s ∧ t.ecc = e :=
  ⟨withEcc s e, valid_withEcc hs h0 h1,
    readout_withEcc s e, rfl⟩

/-! ## Current distance and orbital phase

The current distance runs between perihelion and
aphelion as the chart factor runs over [-1, 1].
The record gives no phase, so it gives no chart
factor, so it does not locate the planet between
its own perihelion and aphelion, let alone in
absolute terms. -/

/-- Main 8. Current distance and phase
obstruction: in the rational chart the current
distance lies between perihelion and aphelion for
every chart factor in [-1, 1], attains both
endpoints, and for an eccentric valid state the
two endpoint distances are distinct while the
readout is one and the same; a circular state
sits at the semimajor axis for every chart
factor. Without a phase datum the record does not
say where between perihelion and aphelion the
planet is now. -/
theorem current_distance_phase_obstruction :
    ∀ (s : State) (_hs : Valid s) (u : Rat)
      (_hu1 : -1 ≤ u) (_hu2 : u ≤ 1),
      statePeri s ≤ distChart s.semi s.ecc u ∧
        distChart s.semi s.ecc u ≤ stateAphe s ∧
        distChart s.semi s.ecc 1 = statePeri s ∧
        distChart s.semi s.ecc (-1) = stateAphe s ∧
        (0 < s.ecc →
          distChart s.semi s.ecc 1 <
            distChart s.semi s.ecc (-1)) ∧
        (s.ecc = 0 →
          distChart s.semi s.ecc u = s.semi) := by
  intro s hs u hu1 hu2
  obtain ⟨-, ha, he0, he1, -⟩ := hs
  refine ⟨perihelion_le_distChart (by grind) he0 hu2,
    distChart_le_aphelion (by grind) he0 hu1,
    distChart_perihelion s.semi s.ecc,
    distChart_aphelion s.semi s.ecc, ?_, ?_⟩
  · intro he
    rw [distChart_perihelion, distChart_aphelion]
    have h := aphelion_sub_perihelion s.semi s.ecc
    have hp : 0 < 2 * s.semi * s.ecc :=
      Rat.mul_pos (Rat.mul_pos (by grind) ha) he
    grind
  · intro he
    rw [he]
    exact distChart_circular s.semi u

theorem phase_attainment {s : State}
    (hs : Valid s) (p : Rat) :
    ∃ t : State, Valid t ∧
      readout t = readout s ∧ t.phase = p :=
  ⟨withPhase s p, valid_withPhase hs p,
    readout_withPhase s p, rfl⟩

/-! ## Vis-viva: mean motion fixed, speed now not

Scaled speed squared in declared normalized units
is 2/r - 1/a. At perihelion it is (1+e)/q, at
aphelion (1-e)/Q, and perihelion passage is the
faster. Both e and the current distance r are
withheld, so the instantaneous speed is not
determined by the readout, even though the mean
motion is (Main 4). -/

/-- Main 9. Vis-viva in declared normalized
units: scaled speed squared at perihelion is
(1+e)/q and at aphelion is (1-e)/Q; for an
eccentric valid state perihelion passage is
strictly faster than aphelion passage; and the
instantaneous speed is not determined by the
readout, since a circular alternative and an
eccentric alternative with the identical readout
have different perihelion speed squared, while
the mean motion, a function of the semimajor axis
alone, agrees. The normalization is a unit
choice, not data. -/
theorem vis_viva_speed_not_determined :
    ∀ (s : State) (_hs : Valid s),
      visViva s.semi (statePeri s) =
          (1 + s.ecc) / statePeri s ∧
        visViva s.semi (stateAphe s) =
          (1 - s.ecc) / stateAphe s ∧
        (0 < s.ecc →
          visViva s.semi (stateAphe s) <
            visViva s.semi (statePeri s)) ∧
        ∃ t₁ t₂ : State, Valid t₁ ∧ Valid t₂ ∧
          readout t₁ = readout s ∧
          readout t₂ = readout s ∧
          meanMotionSq t₁.semi =
            meanMotionSq t₂.semi ∧
          visViva t₁.semi (statePeri t₁) ≠
            visViva t₂.semi (statePeri t₂) := by
  intro s hs
  have hs0 := hs
  obtain ⟨-, ha, he0, he1, -⟩ := hs0
  refine ⟨visViva_perihelion (a := s.semi)
      (e := s.ecc) (by grind) (by grind),
    visViva_aphelion (a := s.semi) (e := s.ecc)
      (by grind) (by grind), ?_, ?_⟩
  · intro he
    apply visViva_antitone (perihelion_pos ha he1)
      (by
        have h1 : s.semi ≤ stateAphe s :=
          semi_le_aphelion (by grind) he0
        grind)
    have h := aphelion_sub_perihelion s.semi s.ecc
    have hp : 0 < 2 * s.semi * s.ecc :=
      Rat.mul_pos (Rat.mul_pos (by grind) ha) he
    show statePeri s < stateAphe s
    unfold statePeri stateAphe
    grind
  · refine ⟨withEcc s 0, withEcc s (1 / 2),
      valid_withEcc hs (by grind) (by grind),
      valid_withEcc hs (by grind) (by grind),
      readout_withEcc s 0, readout_withEcc s (1 / 2),
      rfl, ?_⟩
    show visViva s.semi (perihelion s.semi 0) ≠
      visViva s.semi (perihelion s.semi (1 / 2))
    rw [perihelion_circular,
      visViva_circular (by grind)]
    have hq : perihelion s.semi (1 / 2) = s.semi / 2 := by
      unfold perihelion; grind
    rw [hq]
    have h1 : visViva s.semi (s.semi / 2) = 3 / s.semi := by
      unfold visViva; grind
    rw [h1]
    intro heq
    have hp : 0 < (1 : Rat) / s.semi :=
      div_pos_of_pos (by grind) ha
    grind

theorem visViva_at_distChart_between {s : State}
    (hs : Valid s) {u : Rat}
    (hu1 : -1 ≤ u) (hu2 : u ≤ 1) :
    visViva s.semi (stateAphe s) ≤
        visViva s.semi (distChart s.semi s.ecc u) ∧
      visViva s.semi (distChart s.semi s.ecc u) ≤
        visViva s.semi (statePeri s) := by
  have hs0 := hs
  obtain ⟨-, ha, he0, he1, -⟩ := hs0
  have hdist := current_distance_phase_obstruction
    s hs u hu1 hu2
  have hpos : 0 < distChart s.semi s.ecc u :=
    distChart_pos ha he0 he1 hu2
  have hperi : 0 < statePeri s :=
    perihelion_pos ha he1
  have haphe : 0 < stateAphe s := by
    have h1 : s.semi ≤ stateAphe s :=
      semi_le_aphelion (by grind) he0
    grind
  constructor
  · by_cases h : distChart s.semi s.ecc u =
        stateAphe s
    · rw [h]; grind
    · have hlt : distChart s.semi s.ecc u <
          stateAphe s := by grind
      have := visViva_antitone (_a := s.semi) hpos haphe hlt
      grind
  · by_cases h : statePeri s =
        distChart s.semi s.ecc u
    · rw [← h]; grind
    · have hlt : statePeri s <
          distChart s.semi s.ecc u := by grind
      have := visViva_antitone (_a := s.semi) hperi hpos hlt
      grind

/-! ## Spin axis and spin rate attainment

No detection and no photometry: nothing has been
seen to rotate. Every axis direction and every
signed rate, prograde or retrograde, is attained
at the identical readout, in the window whenever
the base state is. -/

/-- Main 11. Spin axis attainment: every unit
chart direction is the spin axis of a valid state
with the identical readout, in the preferred
window whenever the base state is, and the
readout trajectories of the alternative and the
base state agree at every time. No direction is
excluded, including the exact opposite of any
proposed axis. -/
theorem spin_axis_attainment_every_direction :
    ∀ (p : Params) (s : State) (_hs : Valid s)
      (u : Vec) (_hu : normSq u = 1) (t : Nat),
      ∃ w : State, Valid w ∧
        readout w = readout s ∧
        w.spinAxis = u ∧
        (InWindow s → InWindow w) ∧
        readout (evolve p w t) =
          readout (evolve p s t) := by
  intro p s hs u hu t
  exact ⟨withAxis s u, valid_withAxis hs hu,
    readout_withAxis s u, rfl,
    fun hwin => inWindow_withAxis hwin u,
    readout_trajectory_withAxis p s u t⟩

/-- Main 12. Signed spin rate is free: prograde
and retrograde rates of any prescribed size are
both attained at the identical readout, in the
window whenever the base state is; the spin phase
then advances by exactly the signed rate per tick
in closed form, so the two alternatives rotate in
opposite senses while their readout trajectories
agree at every time. Sign is unconstrained
because nothing has been seen to rotate. -/
theorem spin_rate_sign_free_and_phase :
    ∀ (p : Params) (s : State) (_hs : Valid s)
      (r : Rat) (_hr : 0 < r) (t : Nat),
      ∃ w₁ w₂ : State, Valid w₁ ∧ Valid w₂ ∧
        readout w₁ = readout s ∧
        readout w₂ = readout s ∧
        w₁.spinRate = r ∧ w₂.spinRate = -r ∧
        0 < w₁.spinRate ∧ w₂.spinRate < 0 ∧
        (InWindow s → InWindow w₁ ∧ InWindow w₂) ∧
        (evolve p w₁ t).spinPhase =
          w₁.spinPhase + t * r ∧
        (evolve p w₂ t).spinPhase =
          w₂.spinPhase + t * (-r) ∧
        readout (evolve p w₁ t) =
          readout (evolve p s t) ∧
        readout (evolve p w₂ t) =
          readout (evolve p s t) := by
  intro p s hs r hr t
  refine ⟨withRate s r, withRate s (-r),
    valid_withRate hs r, valid_withRate hs (-r),
    readout_withRate s r, readout_withRate s (-r),
    rfl, rfl, hr, by show -r < 0; grind,
    fun hwin => ⟨inWindow_withRate hwin r,
      inWindow_withRate hwin (-r)⟩,
    evolve_spinPhase p (withRate s r) t,
    evolve_spinPhase p (withRate s (-r)) t,
    readout_trajectory_withRate p s r t,
    readout_trajectory_withRate p s (-r) t⟩

theorem spin_rate_attainment {s : State}
    (hs : Valid s) (r : Rat) :
    ∃ t : State, Valid t ∧
      readout t = readout s ∧ t.spinRate = r :=
  ⟨withRate s r, valid_withRate hs r,
    readout_withRate s r, rfl⟩

theorem spin_phase_attainment {s : State}
    (hs : Valid s) (p : Rat) :
    ∃ t : State, Valid t ∧
      readout t = readout s ∧ t.spinPhase = p :=
  ⟨{ s with spinPhase := p }, hs, rfl, rfl⟩

end

end LeanPool.PlanetYSpinPerihelion
