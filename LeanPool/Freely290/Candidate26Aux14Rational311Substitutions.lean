/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedCandidate26Aux14Rational311Piece00Selectors00

/-! # Candidate 26 aux 14 rational 311 substitutions

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section

namespace Freely290

theorem candidate26Aux14Rational311Piece00ResidueCover0 (a b c : Fin 4)
    (h :
      candidate26Aux14Rational311Piece00Good 0
          (matrixValue (regularDiagonalMatrix .oneOneTwo)
              ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            (223 : ℤ) * (0 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 4,
      residueDivisibilityCheck (candidate26Aux14Rational311Piece00Changes i) 4
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (0 : ℤ) % 4] =
        true :=
  by simp [candidate26Aux14Rational311Piece00Good] at h

theorem candidate26Aux14Rational311Piece00ResidueCover1 (a b c : Fin 4)
    (h :
      candidate26Aux14Rational311Piece00Good 1
          (matrixValue (regularDiagonalMatrix .oneOneTwo)
              ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            (223 : ℤ) * (1 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 4,
      residueDivisibilityCheck (candidate26Aux14Rational311Piece00Changes i) 4
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (1 : ℤ) % 4] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate26Aux14Rational311Piece00Selector1A00 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational311Piece00Selector1A00_checked b c h⟩
  · exact
      ⟨candidate26Aux14Rational311Piece00Selector1A01 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational311Piece00Selector1A01_checked b c h⟩
  · exact
      ⟨candidate26Aux14Rational311Piece00Selector1A02 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational311Piece00Selector1A02_checked b c h⟩
  · exact
      ⟨candidate26Aux14Rational311Piece00Selector1A03 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational311Piece00Selector1A03_checked b c h⟩

/-- The candidate 26 aux 14 rational 311 piece 00 data used in the quadratic-form certificates. -/
def candidate26Aux14Rational311Piece00 :
    RationalPeriodicSubstitutionCertificate candidate26Aux14Rational311Matrix
      (regularDiagonalMatrix .oneOneTwo)
    where
  denominator := 4
  denominator_pos := by decide
  coefficient := 223
  count := 4
  changes := candidate26Aux14Rational311Piece00Changes
  changes_checked := candidate26Aux14Rational311Piece00Changes_checked
  shifts := 2
  good := candidate26Aux14Rational311Piece00Good
  good_periodic := candidate26Aux14Rational311Piece00Good_periodic
  canonical := fun _ ↦ True
  normalizes x := ⟨x, rfl, trivial⟩
  residue_cover := by
    intro w a b c _ h
    fin_cases w
    · exact candidate26Aux14Rational311Piece00ResidueCover0 a b c h
    · exact candidate26Aux14Rational311Piece00ResidueCover1 a b c h

/-- The candidate 26 aux 14 rational 311 sources data used in the quadratic-form certificates. -/
def candidate26Aux14Rational311Sources : Fin 1 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![(regularDiagonalMatrix .oneOneTwo)]

/-- The candidate 26 aux 14 rational 311 criteria data used in the quadratic-form certificates. -/
def candidate26Aux14Rational311Criteria :
    ∀ i : Fin 1, PeriodicTernaryRepresentation (candidate26Aux14Rational311Sources i) :=
  (Fin.cases (regularDiagonalPeriodic .oneOneTwo) Fin.rec0)

/-- The candidate 26 aux 14 rational 311 pieces data used in the quadratic-form certificates. -/
def candidate26Aux14Rational311Pieces :
    ∀ i : Fin 1,
      RationalPeriodicSubstitutionCertificate candidate26Aux14Rational311Matrix
        (candidate26Aux14Rational311Sources i) :=
  (Fin.cases candidate26Aux14Rational311Piece00 Fin.rec0)

end Freely290
