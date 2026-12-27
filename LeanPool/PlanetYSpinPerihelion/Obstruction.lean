/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PlanetYSpinPerihelion.Attainment

/-!
# Obstruction: no predictor from the warp readout

Candidate only. No discovery claim. Claims only
what Lean proves.

The readout hands over exact mass, exact
semimajor axis, and exact inclination, more than
the record gives. Three exact obstructions
follow. Perihelion: any prediction misses some
state with the identical readout by at least half
the semimajor axis, because perihelion attains
the whole interval (0, a]. Spin axis: the
antipodal axis, the exact opposite pole, shares
the readout at every time and stays exactly
opposite under precession, so no function of the
readout is the axis. Spin rate: the signed rate
is free with unbounded error, since for any
predicted rate and any bound an alternative with
the identical readout differs by more, prograde
or retrograde. These are not statements about
measurement precision; they are exact
non-identifiability from a readout that already
gives more than the warp does.
-/

namespace LeanPool.PlanetYSpinPerihelion

public section

/-- A concrete valid in-window witness built from
the simulation example constants: mass 0.1,
semimajor axis 130 AU, inclination 10 degrees,
eccentricity 1/13 (derived from example
perihelion 120 AU), unit axis, zero spin rate.
Illustrative point, not a measurement. -/
@[expose] def witnessState : State where
  mass := exampleMass
  semi := exampleSemi
  incl := exampleIncl
  phase := 0
  ecc := 1 / 13
  spinAxis := ⟨1, 0⟩
  spinRate := 0
  spinPhase := 0

theorem witnessState_valid : Valid witnessState := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [witnessState, exampleMass, exampleSemi,
      normSq] <;> grind

theorem witnessState_inWindow :
    InWindow witnessState := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := example_in_window
  exact ⟨h1, h2, h3, h4, h5⟩

theorem witnessState_peri :
    statePeri witnessState = examplePeri := by
  show perihelion exampleSemi (1 / 13) = examplePeri
  exact example_eccentricity.2

/-- Generic predictor obstruction: if two valid
states share a readout and differ in a quantity,
no function of the readout returns that quantity
on every valid state. -/
theorem no_predictor_of_pair {α : Type}
    (g : State → α) {s t : State}
    (hs : Valid s) (ht : Valid t)
    (hr : readout s = readout t)
    (hg : g s ≠ g t) :
    ¬ ∃ f : Readout → α,
      ∀ w : State, Valid w → f (readout w) = g w := by
  rintro ⟨f, hf⟩
  apply hg
  rw [← hf s hs, ← hf t ht, hr]

/-! ## Perihelion minimax -/

/-- Main 7. Perihelion minimax and no predictor:
for a valid state with semimajor axis `a`, every
predicted perihelion misses some valid state with
the identical readout (in the window whenever the
base state is) by at least `a / 2`, and no
function of the exact readout is the perihelion
on every valid state. The bound is derived from
attainment over the whole interval (0, a]: a
prediction at or below a/2 misses the circular
alternative, a prediction above 3a/2 misses it
from the other side, and in between a sufficiently
eccentric alternative is at least a/2 away. That
eccentric alternative is a statement about the
record giving no perihelion bound, not a claim
that small perihelion is physically viable. -/
theorem perihelion_minimax_no_predictor :
    ∀ (s : State) (_hs : Valid s) (pred : Rat),
      (∃ t : State, Valid t ∧
        readout t = readout s ∧
        (InWindow s → InWindow t) ∧
        s.semi / 2 ≤ absRat (pred - statePeri t)) ∧
      ¬ ∃ f : Readout → Rat,
        ∀ w : State, Valid w →
          f (readout w) = statePeri w := by
  intro s hs pred
  have hs0 := hs
  obtain ⟨-, ha, -, -, -⟩ := hs0
  constructor
  · by_cases h1 : pred ≤ s.semi / 2
    · obtain ⟨t, ht, hr, hperi, -, hwin, -, -⟩ :=
        perihelion_attainment_and_example s hs s.semi
          ha (by grind)
      refine ⟨t, ht, hr, hwin, ?_⟩
      rw [hperi]
      have h := neg_le_absRat (pred - s.semi)
      grind
    · by_cases h2 : 3 * s.semi / 2 < pred
      · obtain ⟨t, ht, hr, hperi, -, hwin, -, -⟩ :=
          perihelion_attainment_and_example s hs
            s.semi ha (by grind)
        refine ⟨t, ht, hr, hwin, ?_⟩
        rw [hperi]
        have h := le_absRat (pred - s.semi)
        grind
      · -- pred in (a/2, 3a/2]: take q = (pred - a/2)/2,
        -- which lies in (0, a] and is at least a/2 away.
        have hq0 : 0 < (pred - s.semi / 2) / 2 := by
          grind
        have hqa : (pred - s.semi / 2) / 2 ≤
            s.semi := by grind
        obtain ⟨t, ht, hr, hperi, -, hwin, -, -⟩ :=
          perihelion_attainment_and_example s hs
            ((pred - s.semi / 2) / 2) hq0 hqa
        refine ⟨t, ht, hr, hwin, ?_⟩
        rw [hperi]
        have h := le_absRat
          (pred - (pred - s.semi / 2) / 2)
        grind
  · -- Circular versus half-eccentric alternatives.
    apply no_predictor_of_pair statePeri
      (s := withEcc s 0) (t := withEcc s (1 / 2))
    · exact valid_withEcc hs (by grind) (by grind)
    · exact valid_withEcc hs (by grind) (by grind)
    · rw [readout_withEcc, readout_withEcc]
    · show perihelion s.semi 0 ≠
        perihelion s.semi (1 / 2)
      rw [perihelion_circular]
      unfold perihelion
      intro heq
      have hp := Rat.mul_pos ha (show (0 : Rat) <
        1 / 2 by grind)
      grind

theorem perihelion_predictor_misses_window :
    ∀ (pred : Rat),
      ∃ t : State, Valid t ∧ InWindow t ∧
        readout t = readout witnessState ∧
        exampleSemi / 2 ≤
          absRat (pred - statePeri t) := by
  intro pred
  obtain ⟨⟨t, ht, hr, hwin, hmiss⟩, -⟩ :=
    perihelion_minimax_no_predictor witnessState
      witnessState_valid pred
  exact ⟨t, ht, hwin witnessState_inWindow, hr,
    hmiss⟩

/-! ## Spin axis antipode -/

theorem evolve_antipodeAxis (p : Params)
    (s : State) (t : Nat) :
    (evolve p (antipodeAxis s) t).spinAxis =
      vecNeg ((evolve p s t).spinAxis) := by
  rw [evolve_spinAxis, evolve_spinAxis,
    spinAxis_antipodeAxis, rotPow_neg]

theorem antipodeAxis_axis_ne {s : State}
    (hs : Valid s) :
    (antipodeAxis s).spinAxis ≠ s.spinAxis := by
  rw [spinAxis_antipodeAxis]
  exact vecNeg_ne_self_of_unit hs.2.2.2.2

/-- Main 10. Spin axis antipode and no predictor:
a valid state and its antipodal-axis alternative
are both valid, share the readout at every time,
keep exactly opposite spin axes at every time
under the declared precession, at squared chart
distance exactly four (the widest separation of
unit axes), and no function of the exact readout
is the spin axis on every valid state. The warp
does not distinguish a pole from its opposite. -/
theorem spin_axis_antipodal_no_predictor :
    ∀ (p : Params) (s : State) (_hs : Valid s)
      (t : Nat),
      Valid (antipodeAxis s) ∧
        readout (evolve p (antipodeAxis s) t) =
          readout (evolve p s t) ∧
        (evolve p (antipodeAxis s) t).spinAxis =
          vecNeg ((evolve p s t).spinAxis) ∧
        (∀ (_hunit : p.axisRotA * p.axisRotA +
            p.axisRotB * p.axisRotB = 1),
          distSq (evolve p s t).spinAxis
              (evolve p (antipodeAxis s) t).spinAxis =
            4) ∧
        ¬ ∃ f : Readout → Vec,
          ∀ w : State, Valid w →
            f (readout w) = w.spinAxis := by
  intro p s hs t
  refine ⟨valid_antipodeAxis hs,
    readout_trajectory_antipodeAxis p s t,
    evolve_antipodeAxis p s t, ?_, ?_⟩
  · intro hunit
    rw [evolve_antipodeAxis, distSq_neg_self,
      evolve_spinAxis, normSq_rotPow hunit,
      hs.2.2.2.2]
    grind
  · apply no_predictor_of_pair State.spinAxis
      (s := s) (t := antipodeAxis s) hs
      (valid_antipodeAxis hs)
      (readout_antipodeAxis s).symm
    exact fun h => antipodeAxis_axis_ne hs h.symm

/-! ## Spin rate unbounded error -/

/-- Main 13. Spin rate error is unbounded and no
predictor exists: for a valid state, any
predicted signed rate, and any error bound, some
valid state with the identical readout (in the
window whenever the base state is) has a signed
spin rate differing from the prediction by more
than the bound; the alternative can be taken
prograde beyond the bound or retrograde beyond
the bound; and no function of the exact readout
is the spin rate on every valid state. There is
no finite error bar on rotation speed from the
warp, in either sense of rotation. -/
theorem spin_rate_error_unbounded_no_predictor :
    ∀ (s : State) (_hs : Valid s)
      (pred bound : Rat),
      (∃ t : State, Valid t ∧
        readout t = readout s ∧
        (InWindow s → InWindow t) ∧
        bound < absRat (t.spinRate - pred) ∧
        pred + bound < t.spinRate) ∧
      (∃ t : State, Valid t ∧
        readout t = readout s ∧
        (InWindow s → InWindow t) ∧
        bound < absRat (t.spinRate - pred) ∧
        t.spinRate < pred - bound) ∧
      ¬ ∃ f : Readout → Rat,
        ∀ w : State, Valid w →
          f (readout w) = w.spinRate := by
  intro s hs pred bound
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨withRate s (pred + bound + 1),
      valid_withRate hs _, readout_withRate s _,
      fun hwin => inWindow_withRate hwin _, ?_, ?_⟩
    · show bound < absRat (pred + bound + 1 - pred)
      have h := le_absRat (pred + bound + 1 - pred)
      grind
    · show pred + bound < pred + bound + 1
      grind
  · refine ⟨withRate s (pred - bound - 1),
      valid_withRate hs _, readout_withRate s _,
      fun hwin => inWindow_withRate hwin _, ?_, ?_⟩
    · show bound < absRat (pred - bound - 1 - pred)
      have h := neg_le_absRat (pred - bound - 1 - pred)
      grind
    · show pred - bound - 1 < pred - bound
      grind
  · apply no_predictor_of_pair State.spinRate
      (s := withRate s 1) (t := withRate s (-1))
    · exact valid_withRate hs 1
    · exact valid_withRate hs (-1)
    · rw [readout_withRate, readout_withRate]
    · show (1 : Rat) ≠ -1
      grind

theorem spin_rate_predictor_misses_window :
    ∀ (pred bound : Rat),
      ∃ t : State, Valid t ∧ InWindow t ∧
        readout t = readout witnessState ∧
        bound < absRat (t.spinRate - pred) := by
  intro pred bound
  obtain ⟨⟨t, ht, hr, hwin, hmiss, -⟩, -, -⟩ :=
    spin_rate_error_unbounded_no_predictor
      witnessState witnessState_valid pred bound
  exact ⟨t, ht, hwin witnessState_inWindow, hr,
    hmiss⟩

/-! ## What a resolving datum must do

Any extra datum that, together with the readout,
determines a withheld quantity must separate the
alternatives above. A datum that is itself a
function of the readout cannot. Detection
astrometry and photometry are the physical
candidates; the warp plane is not. -/

theorem resolving_datum_separates_ecc {α : Type}
    (datum : State → α)
    (hdet : ∀ s t : State, Valid s → Valid t →
      readout s = readout t → datum s = datum t →
      statePeri s = statePeri t)
    {s : State} (hs : Valid s) :
    datum (withEcc s 0) ≠ datum (withEcc s (1 / 2)) := by
  intro hd
  have h := hdet _ _ (valid_withEcc hs (by grind)
    (by grind)) (valid_withEcc hs (by grind)
    (by grind)) (by rw [readout_withEcc,
    readout_withEcc]) hd
  have hne : statePeri (withEcc s 0) ≠
      statePeri (withEcc s (1 / 2)) := by
    show perihelion s.semi 0 ≠
      perihelion s.semi (1 / 2)
    rw [perihelion_circular]
    unfold perihelion
    intro heq
    have ha : 0 < s.semi := hs.2.1
    have hp := Rat.mul_pos ha (show (0 : Rat) <
      1 / 2 by grind)
    grind
  exact hne h

theorem resolving_datum_separates_axis {α : Type}
    (datum : State → α)
    (hdet : ∀ s t : State, Valid s → Valid t →
      readout s = readout t → datum s = datum t →
      s.spinAxis = t.spinAxis)
    {s : State} (hs : Valid s) :
    datum s ≠ datum (antipodeAxis s) := by
  intro hd
  have h := hdet s (antipodeAxis s) hs
    (valid_antipodeAxis hs)
    (readout_antipodeAxis s).symm hd
  exact antipodeAxis_axis_ne hs h.symm

theorem resolving_datum_separates_rate {α : Type}
    (datum : State → α)
    (hdet : ∀ s t : State, Valid s → Valid t →
      readout s = readout t → datum s = datum t →
      s.spinRate = t.spinRate)
    {s : State} (hs : Valid s) :
    datum (withRate s 1) ≠ datum (withRate s (-1)) := by
  intro hd
  have h := hdet _ _ (valid_withRate hs 1)
    (valid_withRate hs (-1))
    (by rw [readout_withRate, readout_withRate]) hd
  have h' : (1 : Rat) = -1 := h
  grind

theorem readout_function_resolves_nothing
    {α : Type} (f : Readout → α)
    (g : State → α) {s t : State}
    (hr : readout s = readout t)
    (hg : g s ≠ g t) :
    ¬ ∀ w : State, f (readout w) = g w := by
  intro hf
  apply hg
  rw [← hf s, ← hf t, hr]

end

end LeanPool.PlanetYSpinPerihelion
