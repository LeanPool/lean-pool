/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedCandidate26Aux14Rational247Piece00Selectors00

/-! # Candidate 26 aux 14 rational 247 substitutions

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section

namespace Freely290

theorem candidate26Aux14Rational247Piece00ResidueCover0 (a b c : Fin 2)
    (h :
      candidate26Aux14Rational247Piece00Good 0
          (matrixValue (oneTwoThreeNeighborElevenMatrix)
              ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            (1958 : ℤ) * (0 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 1,
      residueDivisibilityCheck (candidate26Aux14Rational247Piece00Changes i) 2
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (0 : ℤ) % 2] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate26Aux14Rational247Piece00Selector0A00 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational247Piece00Selector0A00_checked b c h⟩
  · exact
      ⟨candidate26Aux14Rational247Piece00Selector0A01 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational247Piece00Selector0A01_checked b c h⟩

/-- The candidate 26 aux 14 rational 247 piece 00 data used in the quadratic-form certificates. -/
def candidate26Aux14Rational247Piece00 :
    RationalPeriodicSubstitutionCertificate candidate26Aux14Rational247Matrix
      (oneTwoThreeNeighborElevenMatrix)
    where
  denominator := 2
  denominator_pos := by decide
  coefficient := 1958
  count := 1
  changes := candidate26Aux14Rational247Piece00Changes
  changes_checked := candidate26Aux14Rational247Piece00Changes_checked
  shifts := 1
  good := candidate26Aux14Rational247Piece00Good
  good_periodic := candidate26Aux14Rational247Piece00Good_periodic
  canonical := fun _ ↦ True
  normalizes x := ⟨x, rfl, trivial⟩
  residue_cover := by
    intro w a b c _ h
    fin_cases w
    · exact candidate26Aux14Rational247Piece00ResidueCover0 a b c h

/-- The candidate 26 aux 14 rational 247 sources data used in the quadratic-form certificates. -/
def candidate26Aux14Rational247Sources : Fin 1 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![(oneTwoThreeNeighborElevenMatrix)]

/-- The candidate 26 aux 14 rational 247 criteria data used in the quadratic-form certificates. -/
def candidate26Aux14Rational247Criteria :
    ∀ i : Fin 1, PeriodicTernaryRepresentation (candidate26Aux14Rational247Sources i) :=
  (Fin.cases (oneTwoThreeNeighborElevenPeriodic) Fin.rec0)

/-- The candidate 26 aux 14 rational 247 pieces data used in the quadratic-form certificates. -/
def candidate26Aux14Rational247Pieces :
    ∀ i : Fin 1,
      RationalPeriodicSubstitutionCertificate candidate26Aux14Rational247Matrix
        (candidate26Aux14Rational247Sources i) :=
  (Fin.cases candidate26Aux14Rational247Piece00 Fin.rec0)

end Freely290
