/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27NormalizedNorm130
public import LeanPool.Freely290.Candidate27NormalizedNorm004
public import LeanPool.Freely290.DetSeventyFourNaturalPair
public import LeanPool.Freely290.PeriodicWordWindow

/-! # Candidate 27 radical word 260 d130 d4

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for candidate 27 radical word 260 d 130 d 4 criterion. -/
def candidate27RadicalWord260D130D4Criterion :=
  (packedCandidate27OrdinaryCriterion130.union candidate27OrdinaryCriterion004 (P := 260)
    (by decide) (by decide))
private def candidate27RadicalWord260D130D4Part0 :=
  freelyPackedNat%[
      0x4b,
      0x0a5011880a50d225852808c405286912c294046202943489614a0231014a1a44,
      0xb0a5011880a50d225852808c405286912c294046202943489614a0231014a1a4
    ]
private theorem candidate27RadicalWord260D130D4Part0Valid (r : Fin 520) :
    candidate27RadicalWord260D130D4Part0.testBit r.val =
      packedCandidate27OrdinaryCriterion130.good (1369 * (r.val : ℤ)) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord260D130D4Part0) (small :=
      candidate27NormalizedNorm130Word) (width := 65) (limit := 520) (by decide)
      (by decide +kernel) (by decide +kernel) r.val r.isLt]
  exact candidate27NormalizedNorm130Valid r.val
private def candidate27RadicalWord260D130D4Part1 :=
  freelyPackedNat%[
      0x99,
      2 × 0x9999999999999999999999999999999999999999999999999999999999999999
    ]
private theorem candidate27RadicalWord260D130D4Part1Valid (r : Fin 520) :
    candidate27RadicalWord260D130D4Part1.testBit r.val =
      candidate27OrdinaryCriterion004.good (1369 * (r.val : ℤ)) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord260D130D4Part1) (small :=
      candidate27NormalizedNorm004Word) (width := 4) (limit := 520) (by decide)
      (by decide +kernel) (by decide +kernel) r.val r.isLt]
  exact candidate27NormalizedNorm004Valid r.val
/-- The packed integer data used for candidate 27 radical word 260 d 130 d 4 doubled. -/
def candidate27RadicalWord260D130D4Doubled :=
  freelyPackedNat%[
      0xdb,
      0x9bd999999bd9dbbd9db999dd9db9f99bdb9d9dfb9b9dbd99f9db9bb999db9bdd,
      0xb9bd999999bd9dbbd9db999dd9db9f99bdb9d9dfb9b9dbd99f9db9bb999db9bd
    ]
theorem candidate27RadicalWord260D130D4Values (r : Fin 520) :
    candidate27RadicalWord260D130D4Doubled.testBit r.val =
      candidate27RadicalWord260D130D4Criterion.good (1369 * (r.val : ℤ)) :=
  by
  rw [show
        candidate27RadicalWord260D130D4Doubled =
          candidate27RadicalWord260D130D4Part0 ||| candidate27RadicalWord260D130D4Part1
        by decide +kernel,
      Nat.testBit_or, candidate27RadicalWord260D130D4Part0Valid r,
      candidate27RadicalWord260D130D4Part1Valid r];
    rfl
private def candidate27RadicalWord260D130D4Except4 :=
  0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
private theorem candidate27RadicalWord260D130D4Except4Valid (r : Fin 260) :
    candidate27RadicalWord260D130D4Except4.testBit r.val = decide (r.val % 4 ≠ 0) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord260D130D4Except4) (small := 0xe)
      (width := 4) (limit := 260) (by decide) (by decide +kernel) (by decide +kernel)
      r.val r.isLt]
  exact
    (by decide +kernel : ∀ v : Fin 4, (0xe : ℕ).testBit v.val = decide (v.val ≠ 0))
      ⟨r.val % 4, Nat.mod_lt _ (by decide)⟩
/-- The packed integer data used for candidate 27 radical word 260 d 130 d 4 required. -/
def candidate27RadicalWord260D130D4Required :=
  0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
theorem candidate27RadicalWord260D130D4Guard (r : Fin 260) :
    candidate27RadicalWord260D130D4Required.testBit r.val = (decide (r.val % 4 ≠ 0)) := by
  rw [show
      candidate27RadicalWord260D130D4Required = candidate27RadicalWord260D130D4Except4 by
      decide +kernel,
    candidate27RadicalWord260D130D4Except4Valid r]

end Freely290
