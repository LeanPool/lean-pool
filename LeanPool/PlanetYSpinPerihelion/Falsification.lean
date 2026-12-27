/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PlanetYSpinPerihelion.Obstruction

/-!
# Falsification criteria and the declared verdict

Candidate only. No discovery claim. The warp is
not robust. Claims only what Lean proves.

A defensible claim about spin axis, rotation
speed, or perihelion needs two ingredients the
current record does not have: evidence-level warp
significance and a resolving datum. Detection
astrometry resolves orbital phase and, over an
arc, eccentricity and perihelion; photometry, a
lightcurve, resolves spin period and, with
geometry, the axis. The warp alone resolves none
of them, at any significance, because the readout
trajectory is blind to all of them at every time
(Main 3) and the alternatives attain their full
ranges at the identical readout (Mains 6, 11,
12). On significance the record is not there
either: warp confidence 98 percent at 80-400 AU
and 96 percent at 80-200 AU is candidate-level,
and every independent SBDynT-like tier is below
the 2 sigma floor. The classifier is not official
SBDynT, mismatch runs both ways, and nothing here
refutes the paper; official SBDynT on the current
catalog plus Rubin growth decides the warp, and
only a detection decides spin and perihelion.
-/

namespace LeanPool.PlanetYSpinPerihelion

public section

/-- A spin/perihelion claim is defensible in this
package only at evidence-level significance with
a resolving datum in hand (detection astrometry
for phase and perihelion, photometry for spin).
Both clauses are declared criteria, stated before
any new data. -/
@[expose] def SpinPeriDefensible (sigma : Rat)
    (resolved : Prop) : Prop :=
  sigmaEvidence ≤ sigma ∧ resolved

/-- A spin/perihelion claim is killed at
below-floor significance or without a resolving
datum. -/
@[expose] def SpinPeriKilled (sigma : Rat)
    (resolved : Prop) : Prop :=
  sigma < sigmaFloor ∨ ¬ resolved

theorem defensible_sigma {sigma : Rat}
    {resolved : Prop}
    (h : SpinPeriDefensible sigma resolved) :
    sigmaEvidence ≤ sigma := h.1

theorem defensible_resolved {sigma : Rat}
    {resolved : Prop}
    (h : SpinPeriDefensible sigma resolved) :
    resolved := h.2

theorem killed_of_below_floor {sigma : Rat}
    {resolved : Prop} (h : sigma < sigmaFloor) :
    SpinPeriKilled sigma resolved :=
  Or.inl h

theorem killed_of_unresolved {sigma : Rat}
    {resolved : Prop} (h : ¬ resolved) :
    SpinPeriKilled sigma resolved :=
  Or.inr h

theorem not_defensible_of_below_evidence
    {sigma : Rat} {resolved : Prop}
    (h : sigma < sigmaEvidence) :
    ¬ SpinPeriDefensible sigma resolved := by
  intro hd
  have h1 := hd.1
  unfold sigmaEvidence at h h1
  grind

theorem not_defensible_of_unresolved
    {sigma : Rat} {resolved : Prop}
    (h : ¬ resolved) :
    ¬ SpinPeriDefensible sigma resolved :=
  fun hd => h hd.2

/-- Main 14. The declared record, candidate only:
warp confidence 96 percent at 80-200 AU below 98
percent at 80-400 AU, both below certainty; the
preferred window nonempty with the simulation
example inside it (mass 0.1, semimajor axis 130
AU, inclination 10 degrees) and its perihelion
120 AU at derived eccentricity 1/13, illustrative
input not a measurement; every independent tier
below the 2 sigma floor; and the minimax,
antipode, and unbounded-rate guarantees holding
at the witness readout. Nothing in the record
names a spin axis, a spin rate, an eccentricity,
or a perihelion bound. -/
theorem declared_record_candidate_only :
    confNarrow < confWide ∧ confWide < 100 ∧
      massMin ≤ exampleMass ∧
      exampleMass ≤ massMax ∧
      semiMin ≤ exampleSemi ∧
      exampleSemi ≤ semiMax ∧
      inclMin ≤ exampleIncl ∧
      eccOfPeri exampleSemi examplePeri = 1 / 13 ∧
      perihelion exampleSemi (1 / 13) =
        examplePeri ∧
      sigmaStrict < sigmaFloor ∧
      sigmaModerate < sigmaFloor ∧
      sigmaAnyClone < sigmaFloor ∧
      sigmaNonlibCc < sigmaFloor ∧
      sigmaStrictCc < sigmaFloor ∧
      Valid witnessState ∧ InWindow witnessState ∧
      statePeri witnessState = examplePeri := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := example_in_window
  obtain ⟨t1, t2, t3, t4, t5⟩ := tiers_below_floor
  exact ⟨conf_order.1, conf_order.2, h1, h2, h3,
    h4, h5, example_eccentricity.1,
    example_eccentricity.2, t1, t2, t3, t4, t5,
    witnessState_valid, witnessState_inWindow,
    witnessState_peri⟩

/-- Main 15. Falsification criteria are disjoint
and the declared record is killed, with capstone:
defensible (evidence significance plus resolving
datum) and killed (below floor or no resolving
datum) never hold together; every independent
tier kills regardless of datum; no resolving
datum kills at any significance; and on the
declared record no perihelion, spin-axis, or
spin-rate claim is defensible, while the
obstructions stand exactly: perihelion prediction
misses an identical-readout alternative by at
least half the semimajor axis, the antipodal axis
shares the readout at every time, and spin-rate
error is unbounded in both senses. Detection
astrometry and photometry can resolve phase,
perihelion, and spin; the warp alone cannot.
Candidate only, warp not robust. -/
theorem falsification_criteria_disjoint_capstone :
    ∀ (p : Params) (sigma : Rat) (resolved : Prop),
      ¬ (SpinPeriDefensible sigma resolved ∧
          SpinPeriKilled sigma resolved) ∧
        (sigma < sigmaFloor →
          SpinPeriKilled sigma resolved) ∧
        (¬ resolved →
          SpinPeriKilled sigma resolved) ∧
        (∀ tier : Rat,
          tier = sigmaStrict ∨ tier = sigmaModerate ∨
            tier = sigmaAnyClone ∨
            tier = sigmaNonlibCc ∨
            tier = sigmaStrictCc →
          SpinPeriKilled tier resolved ∧
            ¬ SpinPeriDefensible tier resolved) ∧
        (¬ resolved →
          ¬ SpinPeriDefensible sigma resolved) ∧
        (∀ pred : Rat, ∃ t : State, Valid t ∧
          InWindow t ∧
          readout t = readout witnessState ∧
          exampleSemi / 2 ≤
            absRat (pred - statePeri t)) ∧
        (∀ t : Nat,
          readout (evolve p (antipodeAxis witnessState)
              t) =
            readout (evolve p witnessState t)) ∧
        (∀ pred bound : Rat, ∃ t : State, Valid t ∧
          InWindow t ∧
          readout t = readout witnessState ∧
          bound < absRat (t.spinRate - pred)) := by
  intro p sigma resolved
  refine ⟨?_, killed_of_below_floor,
    killed_of_unresolved, ?_,
    not_defensible_of_unresolved,
    perihelion_predictor_misses_window,
    fun t => readout_trajectory_antipodeAxis p
      witnessState t,
    spin_rate_predictor_misses_window⟩
  · rintro ⟨hd, hk⟩
    obtain ⟨hev, hres⟩ := hd
    rcases hk with hbelow | hunres
    · unfold sigmaEvidence at hev
      unfold sigmaFloor at hbelow
      grind
    · exact hunres hres
  · intro tier htier
    obtain ⟨t1, t2, t3, t4, t5⟩ := tiers_below_floor
    have hbelow : tier < sigmaFloor := by
      rcases htier with rfl | rfl | rfl | rfl | rfl
      · exact t1
      · exact t2
      · exact t3
      · exact t4
      · exact t5
    refine ⟨killed_of_below_floor hbelow, ?_⟩
    apply not_defensible_of_below_evidence
    unfold sigmaFloor at hbelow
    unfold sigmaEvidence
    grind

end

end LeanPool.PlanetYSpinPerihelion
