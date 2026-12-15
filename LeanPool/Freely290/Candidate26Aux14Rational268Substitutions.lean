/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedCandidate26Aux14Rational268Piece00Selectors00
public import LeanPool.Freely290.GeneratedCandidate26Aux14Rational268Piece01Selectors00
public import LeanPool.Freely290.GeneratedCandidate26Aux14Rational268Piece02Selectors00
public import LeanPool.Freely290.GeneratedCandidate26Aux14Rational268Piece02Selectors01
public import LeanPool.Freely290.GeneratedCandidate26Aux14Rational268Piece02Selectors02

/-! # Candidate 26 aux 14 rational 268 substitutions

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section

namespace Freely290

theorem candidate26Aux14Rational268Piece00ResidueCover0 (a b c : Fin 3)
    (h :
      candidate26Aux14Rational268Piece00Good 0
          (matrixValue ((2 : ℤ) • (regularDiagonalMatrix .threeSquares))
              ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            (86 : ℤ) * (0 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 12,
      residueDivisibilityCheck (candidate26Aux14Rational268Piece00Changes i) 3
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (0 : ℤ) % 3] =
        true :=
  by simp [candidate26Aux14Rational268Piece00Good] at h

theorem candidate26Aux14Rational268Piece00ResidueCover1 (a b c : Fin 3)
    (h :
      candidate26Aux14Rational268Piece00Good 1
          (matrixValue ((2 : ℤ) • (regularDiagonalMatrix .threeSquares))
              ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            (86 : ℤ) * (1 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 12,
      residueDivisibilityCheck (candidate26Aux14Rational268Piece00Changes i) 3
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (1 : ℤ) % 3] =
        true :=
  by simp [candidate26Aux14Rational268Piece00Good] at h

theorem candidate26Aux14Rational268Piece00ResidueCover2 (a b c : Fin 3)
    (h :
      candidate26Aux14Rational268Piece00Good 2
          (matrixValue ((2 : ℤ) • (regularDiagonalMatrix .threeSquares))
              ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            (86 : ℤ) * (2 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 12,
      residueDivisibilityCheck (candidate26Aux14Rational268Piece00Changes i) 3
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (2 : ℤ) % 3] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate26Aux14Rational268Piece00Selector2A00 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational268Piece00Selector2A00_checked b c h⟩
  · exact
      ⟨candidate26Aux14Rational268Piece00Selector2A01 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational268Piece00Selector2A01_checked b c h⟩
  · exact
      ⟨candidate26Aux14Rational268Piece00Selector2A02 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational268Piece00Selector2A02_checked b c h⟩

/-- The candidate 26 aux 14 rational 268 piece 00 data used in the quadratic-form certificates. -/
def candidate26Aux14Rational268Piece00 :
    RationalPeriodicSubstitutionCertificate candidate26Aux14Rational268Matrix
      ((2 : ℤ) • (regularDiagonalMatrix .threeSquares))
    where
  denominator := 3
  denominator_pos := by decide
  coefficient := 86
  count := 12
  changes := candidate26Aux14Rational268Piece00Changes
  changes_checked := candidate26Aux14Rational268Piece00Changes_checked
  shifts := 3
  good := candidate26Aux14Rational268Piece00Good
  good_periodic := candidate26Aux14Rational268Piece00Good_periodic
  canonical := fun _ ↦ True
  normalizes x := ⟨x, rfl, trivial⟩
  residue_cover := by
    intro w a b c _ h
    fin_cases w
    · exact candidate26Aux14Rational268Piece00ResidueCover0 a b c h
    · exact candidate26Aux14Rational268Piece00ResidueCover1 a b c h
    · exact candidate26Aux14Rational268Piece00ResidueCover2 a b c h

theorem candidate26Aux14Rational268Piece01ResidueCover0 (a b c : Fin 3)
    (h :
      candidate26Aux14Rational268Piece01Good 0
          (matrixValue ((2 : ℤ) • (regularDiagonalMatrix .oneTwoThree))
              ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            (129 : ℤ) * (0 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 3,
      residueDivisibilityCheck (candidate26Aux14Rational268Piece01Changes i) 3
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (0 : ℤ) % 3] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate26Aux14Rational268Piece01Selector0A00 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational268Piece01Selector0A00_checked b c h⟩
  · exact
      ⟨candidate26Aux14Rational268Piece01Selector0A01 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational268Piece01Selector0A01_checked b c h⟩
  · exact
      ⟨candidate26Aux14Rational268Piece01Selector0A02 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational268Piece01Selector0A02_checked b c h⟩

/-- The candidate 26 aux 14 rational 268 piece 01 data used in the quadratic-form certificates. -/
def candidate26Aux14Rational268Piece01 :
    RationalPeriodicSubstitutionCertificate candidate26Aux14Rational268Matrix
      ((2 : ℤ) • (regularDiagonalMatrix .oneTwoThree))
    where
  denominator := 3
  denominator_pos := by decide
  coefficient := 129
  count := 3
  changes := candidate26Aux14Rational268Piece01Changes
  changes_checked := candidate26Aux14Rational268Piece01Changes_checked
  shifts := 1
  good := candidate26Aux14Rational268Piece01Good
  good_periodic := candidate26Aux14Rational268Piece01Good_periodic
  canonical := fun _ ↦ True
  normalizes x := ⟨x, rfl, trivial⟩
  residue_cover := by
    intro w a b c _ h
    fin_cases w
    · exact candidate26Aux14Rational268Piece01ResidueCover0 a b c h

theorem candidate26Aux14Rational268Piece02ResidueCover0 (a b c : Fin 9)
    (h :
      candidate26Aux14Rational268Piece02Good 0
          (matrixValue (twoTwoThreeMatrix) ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            (301 : ℤ) * (0 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 12,
      residueDivisibilityCheck (candidate26Aux14Rational268Piece02Changes i) 9
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (0 : ℤ) % 9] =
        true :=
  by simp [candidate26Aux14Rational268Piece02Good] at h

theorem candidate26Aux14Rational268Piece02ResidueCover1 (a b c : Fin 9)
    (h :
      candidate26Aux14Rational268Piece02Good 1
          (matrixValue (twoTwoThreeMatrix) ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            (301 : ℤ) * (1 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 12,
      residueDivisibilityCheck (candidate26Aux14Rational268Piece02Changes i) 9
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (1 : ℤ) % 9] =
        true :=
  by simp [candidate26Aux14Rational268Piece02Good] at h

theorem candidate26Aux14Rational268Piece02ResidueCover2 (a b c : Fin 9)
    (h :
      candidate26Aux14Rational268Piece02Good 2
          (matrixValue (twoTwoThreeMatrix) ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            (301 : ℤ) * (2 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 12,
      residueDivisibilityCheck (candidate26Aux14Rational268Piece02Changes i) 9
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (2 : ℤ) % 9] =
        true :=
  by simp [candidate26Aux14Rational268Piece02Good] at h

theorem candidate26Aux14Rational268Piece02ResidueCover3 (a b c : Fin 9)
    (h :
      candidate26Aux14Rational268Piece02Good 3
          (matrixValue (twoTwoThreeMatrix) ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            (301 : ℤ) * (3 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 12,
      residueDivisibilityCheck (candidate26Aux14Rational268Piece02Changes i) 9
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (3 : ℤ) % 9] =
        true :=
  by simp [candidate26Aux14Rational268Piece02Good] at h

theorem candidate26Aux14Rational268Piece02ResidueCover4 (a b c : Fin 9)
    (h :
      candidate26Aux14Rational268Piece02Good 4
          (matrixValue (twoTwoThreeMatrix) ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            (301 : ℤ) * (4 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 12,
      residueDivisibilityCheck (candidate26Aux14Rational268Piece02Changes i) 9
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (4 : ℤ) % 9] =
        true :=
  by simp [candidate26Aux14Rational268Piece02Good] at h

theorem candidate26Aux14Rational268Piece02ResidueCover5 (a b c : Fin 9)
    (h :
      candidate26Aux14Rational268Piece02Good 5
          (matrixValue (twoTwoThreeMatrix) ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            (301 : ℤ) * (5 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 12,
      residueDivisibilityCheck (candidate26Aux14Rational268Piece02Changes i) 9
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (5 : ℤ) % 9] =
        true :=
  by simp [candidate26Aux14Rational268Piece02Good] at h

theorem candidate26Aux14Rational268Piece02ResidueCover6 (a b c : Fin 9)
    (h :
      candidate26Aux14Rational268Piece02Good 6
          (matrixValue (twoTwoThreeMatrix) ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            (301 : ℤ) * (6 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 12,
      residueDivisibilityCheck (candidate26Aux14Rational268Piece02Changes i) 9
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (6 : ℤ) % 9] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate26Aux14Rational268Piece02Selector6A00 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational268Piece02Selector6A00_checked b c h⟩
  · exact
      ⟨candidate26Aux14Rational268Piece02Selector6A01 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational268Piece02Selector6A01_checked b c h⟩
  · exact
      ⟨candidate26Aux14Rational268Piece02Selector6A02 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational268Piece02Selector6A02_checked b c h⟩
  · exact
      ⟨candidate26Aux14Rational268Piece02Selector6A03 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational268Piece02Selector6A03_checked b c h⟩
  · exact
      ⟨candidate26Aux14Rational268Piece02Selector6A04 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational268Piece02Selector6A04_checked b c h⟩
  · exact
      ⟨candidate26Aux14Rational268Piece02Selector6A05 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational268Piece02Selector6A05_checked b c h⟩
  · exact
      ⟨candidate26Aux14Rational268Piece02Selector6A06 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational268Piece02Selector6A06_checked b c h⟩
  · exact
      ⟨candidate26Aux14Rational268Piece02Selector6A07 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational268Piece02Selector6A07_checked b c h⟩
  · exact
      ⟨candidate26Aux14Rational268Piece02Selector6A08 b c,
        rationalPeriodicResidueBlockCheck_sound
          candidate26Aux14Rational268Piece02Selector6A08_checked b c h⟩

/-- The candidate 26 aux 14 rational 268 piece 02 data used in the quadratic-form certificates. -/
def candidate26Aux14Rational268Piece02 :
    RationalPeriodicSubstitutionCertificate candidate26Aux14Rational268Matrix
      (twoTwoThreeMatrix)
    where
  denominator := 9
  denominator_pos := by decide
  coefficient := 301
  count := 12
  changes := candidate26Aux14Rational268Piece02Changes
  changes_checked := candidate26Aux14Rational268Piece02Changes_checked
  shifts := 7
  good := candidate26Aux14Rational268Piece02Good
  good_periodic := candidate26Aux14Rational268Piece02Good_periodic
  canonical := fun _ ↦ True
  normalizes x := ⟨x, rfl, trivial⟩
  residue_cover := by
    intro w a b c _ h
    fin_cases w
    · exact candidate26Aux14Rational268Piece02ResidueCover0 a b c h
    · exact candidate26Aux14Rational268Piece02ResidueCover1 a b c h
    · exact candidate26Aux14Rational268Piece02ResidueCover2 a b c h
    · exact candidate26Aux14Rational268Piece02ResidueCover3 a b c h
    · exact candidate26Aux14Rational268Piece02ResidueCover4 a b c h
    · exact candidate26Aux14Rational268Piece02ResidueCover5 a b c h
    · exact candidate26Aux14Rational268Piece02ResidueCover6 a b c h

/-- The candidate 26 aux 14 rational 268 sources data used in the quadratic-form certificates. -/
def candidate26Aux14Rational268Sources : Fin 3 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![((2 : ℤ) • (regularDiagonalMatrix .threeSquares)),
    ((2 : ℤ) • (regularDiagonalMatrix .oneTwoThree)), (twoTwoThreeMatrix)]

/-- The candidate 26 aux 14 rational 268 criteria data used in the quadratic-form certificates. -/
def candidate26Aux14Rational268Criteria :
    ∀ i : Fin 3, PeriodicTernaryRepresentation (candidate26Aux14Rational268Sources i) :=
  (Fin.cases ((regularDiagonalPeriodic .threeSquares).scaled 2 (by decide))
    (Fin.cases ((regularDiagonalPeriodic .oneTwoThree).scaled 2 (by decide))
      (Fin.cases (twoTwoThreePeriodic) Fin.rec0)))

/-- The candidate 26 aux 14 rational 268 pieces data used in the quadratic-form certificates. -/
def candidate26Aux14Rational268Pieces :
    ∀ i : Fin 3,
      RationalPeriodicSubstitutionCertificate candidate26Aux14Rational268Matrix
        (candidate26Aux14Rational268Sources i) :=
  (Fin.cases candidate26Aux14Rational268Piece00
    (Fin.cases candidate26Aux14Rational268Piece01
      (Fin.cases candidate26Aux14Rational268Piece02 Fin.rec0)))

end Freely290
