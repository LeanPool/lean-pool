/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28Fullalt174CyclicUnitResidueCover
public import LeanPool.Freely290.RationalCyclicShiftTail

/-! # Candidate 28 fullalt 174 cyclic tail

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

/-- The candidate 28 fullalt 174 cyclic piece data used in the quadratic-form certificates. -/
def candidate28Fullalt174CyclicPiece :
    RationalPeriodicSubstitutionCertificate candidate28Fullalt174Matrix
      (regularDiagonalMatrix .oneOneThree)
    where
  denominator := 7
  denominator_pos := by decide
  coefficient := 335
  count := 17
  changes := candidate28Fullalt174Piece00Changes
  changes_checked := candidate28Fullalt174Piece00Changes_checked
  shifts := 10
  good := candidate28Fullalt174Piece00Good
  good_periodic := candidate28Fullalt174Piece00Good_periodic
  canonical := fun _ ↦ True
  normalizes x := ⟨x, rfl, trivial⟩
  residue_cover := by
    intro w a b c _ h
    fin_cases w
    · exact candidate28Fullalt174Piece00CyclicCover0 a b c h
    · exact candidate28Fullalt174Piece00CyclicCover1 a b c h
    · exact candidate28Fullalt174Piece00CyclicCover2 a b c h
    · exact candidate28Fullalt174Piece00CyclicCover3 a b c h
    · exact candidate28Fullalt174Piece00CyclicCover4 a b c h
    · exact candidate28Fullalt174Piece00CyclicCover5 a b c h
    · exact candidate28Fullalt174Piece00CyclicCover6 a b c h
    · exact candidate28Fullalt174Piece00CyclicCover7 a b c h
    · exact candidate28Fullalt174Piece00CyclicCover8 a b c h
    · exact candidate28Fullalt174Piece00CyclicCover9 a b c h

/-- The candidate 28 fullalt 174 cyclic items data used in the quadratic-form certificates. -/
def candidate28Fullalt174CyclicItems : Fin 7 → List (Fin 10) :=
  ![[0, 1], [9, 2], [6, 1], [3, 1], [3, 4], [1, 2, 5], [3, 2]]
/-- The packed integer data used for candidate 28 fullalt 174 cyclic word. -/
def candidate28Fullalt174CyclicWord : Fin 7 → ℕ :=
  ![0x1ffffffffffffffffffff, 0x1ffffffffffffffffffff, 0x1ffffffffffffffffffff,
    0x1ffffffffffffffffffff, 0x1ffffffffffffffffffff, 0x1ffffffffffffffffffff,
    0x1ffffffffffffffffffff]

/-- The candidate 28 fullalt 174 cyclic tail data used to prove representability. -/
def candidate28Fullalt174CyclicTail :
    PeriodicShiftTailRepresentation candidate28Fullalt174Matrix :=
  rationalCyclicShiftTail (oneOneThreeDepthTwoPeriodic) candidate28Fullalt174CyclicPiece
    27135 0x1bfdfefb7fbfdfeff7fbe candidate28Fullalt174CyclicItems
    candidate28Fullalt174CyclicWord (by decide +kernel) (by decide +kernel)
    (by
      change
        ∀ s : Fin 7,
          cyclicNormShiftCover 81 0x1bfdfefb7fbfdfeff7fbe
              (fun w : Fin 10 ↦ 335 * w.val ^ 2) (candidate28Fullalt174CyclicItems s) =
            candidate28Fullalt174CyclicWord s
      decide +kernel)
    (by
      change
        ∀ (s : Fin 7) (t : Fin 81),
          Squarefree (s.val.gcd 7) →
            Squarefree (t.val.gcd 81) →
              s.val % 1 = t.val % 1 →
                (candidate28Fullalt174CyclicWord s).testBit t.val = true
      decide +kernel)

end Freely290
