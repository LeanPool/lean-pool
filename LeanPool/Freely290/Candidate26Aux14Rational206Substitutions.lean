/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedCandidate26Aux14Rational206Piece00Selectors00
public import LeanPool.Freely290.GeneratedCandidate26Aux14Rational206Piece01Selectors00

/-! # Candidate 26 aux 14 rational 206 substitutions

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section

namespace Freely290

theorem candidate26Aux14Rational206Piece00ResidueCover0 (a b c : Fin 3)
    (h :
      candidate26Aux14Rational206Piece00Good 0
          (matrixValue (oneTwoSixMatrix) ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            (11 : ℤ) * (0 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 3,
      residueDivisibilityCheck (candidate26Aux14Rational206Piece00Changes i) 3
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (0 : ℤ) % 3] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate26Aux14Rational206Piece00Selector0A00 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational206Piece00Selector0A00_checked b c h⟩
  · exact
      ⟨candidate26Aux14Rational206Piece00Selector0A01 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational206Piece00Selector0A01_checked b c h⟩
  · exact
      ⟨candidate26Aux14Rational206Piece00Selector0A02 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational206Piece00Selector0A02_checked b c h⟩

theorem candidate26Aux14Rational206Piece00ResidueCover1 (a b c : Fin 3)
    (h :
      candidate26Aux14Rational206Piece00Good 1
          (matrixValue (oneTwoSixMatrix) ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            (11 : ℤ) * (1 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 3,
      residueDivisibilityCheck (candidate26Aux14Rational206Piece00Changes i) 3
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (1 : ℤ) % 3] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate26Aux14Rational206Piece00Selector1A00 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational206Piece00Selector1A00_checked b c h⟩
  · exact
      ⟨candidate26Aux14Rational206Piece00Selector1A01 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational206Piece00Selector1A01_checked b c h⟩
  · exact
      ⟨candidate26Aux14Rational206Piece00Selector1A02 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational206Piece00Selector1A02_checked b c h⟩

/-- The candidate 26 aux 14 rational 206 piece 00 data used in the quadratic-form certificates. -/
def candidate26Aux14Rational206Piece00 :
    RationalPeriodicSubstitutionCertificate candidate26Aux14Rational206Matrix
      (oneTwoSixMatrix)
    where
  denominator := 3
  denominator_pos := by decide
  coefficient := 11
  count := 3
  changes := candidate26Aux14Rational206Piece00Changes
  changes_checked := candidate26Aux14Rational206Piece00Changes_checked
  shifts := 2
  good := candidate26Aux14Rational206Piece00Good
  good_periodic := candidate26Aux14Rational206Piece00Good_periodic
  canonical := fun _ ↦ True
  normalizes x := ⟨x, rfl, trivial⟩
  residue_cover := by
    intro w a b c _ h
    fin_cases w
    · exact candidate26Aux14Rational206Piece00ResidueCover0 a b c h
    · exact candidate26Aux14Rational206Piece00ResidueCover1 a b c h

theorem candidate26Aux14Rational206Piece01ResidueCover0 (a b c : Fin 3)
    (h :
      candidate26Aux14Rational206Piece01Good 0
          (matrixValue ((3 : ℤ) • (regularDiagonalMatrix .threeSquares))
              ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            (11 : ℤ) * (0 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 6,
      residueDivisibilityCheck (candidate26Aux14Rational206Piece01Changes i) 3
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (0 : ℤ) % 3] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate26Aux14Rational206Piece01Selector0A00 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational206Piece01Selector0A00_checked b c h⟩
  · exact
      ⟨candidate26Aux14Rational206Piece01Selector0A01 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational206Piece01Selector0A01_checked b c h⟩
  · exact
      ⟨candidate26Aux14Rational206Piece01Selector0A02 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational206Piece01Selector0A02_checked b c h⟩

/-- The candidate 26 aux 14 rational 206 piece 01 data used in the quadratic-form certificates. -/
def candidate26Aux14Rational206Piece01 :
    RationalPeriodicSubstitutionCertificate candidate26Aux14Rational206Matrix
      ((3 : ℤ) • (regularDiagonalMatrix .threeSquares))
    where
  denominator := 3
  denominator_pos := by decide
  coefficient := 11
  count := 6
  changes := candidate26Aux14Rational206Piece01Changes
  changes_checked := candidate26Aux14Rational206Piece01Changes_checked
  shifts := 1
  good := candidate26Aux14Rational206Piece01Good
  good_periodic := candidate26Aux14Rational206Piece01Good_periodic
  canonical := fun _ ↦ True
  normalizes x := ⟨x, rfl, trivial⟩
  residue_cover := by
    intro w a b c _ h
    fin_cases w
    · exact candidate26Aux14Rational206Piece01ResidueCover0 a b c h

/-- The candidate 26 aux 14 rational 206 sources data used in the quadratic-form certificates. -/
def candidate26Aux14Rational206Sources : Fin 2 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![(oneTwoSixMatrix), ((3 : ℤ) • (regularDiagonalMatrix .threeSquares))]

/-- The candidate 26 aux 14 rational 206 criteria data used in the quadratic-form certificates. -/
def candidate26Aux14Rational206Criteria :
    ∀ i : Fin 2, PeriodicTernaryRepresentation (candidate26Aux14Rational206Sources i) :=
  (Fin.cases (oneTwoSixPeriodic)
    (Fin.cases ((regularDiagonalPeriodic .threeSquares).scaled 3 (by decide)) Fin.rec0))

/-- The candidate 26 aux 14 rational 206 pieces data used in the quadratic-form certificates. -/
def candidate26Aux14Rational206Pieces :
    ∀ i : Fin 2,
      RationalPeriodicSubstitutionCertificate candidate26Aux14Rational206Matrix
        (candidate26Aux14Rational206Sources i) :=
  (Fin.cases candidate26Aux14Rational206Piece00
    (Fin.cases candidate26Aux14Rational206Piece01 Fin.rec0))

end Freely290
