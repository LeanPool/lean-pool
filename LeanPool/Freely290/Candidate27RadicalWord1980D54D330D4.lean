/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27NormalizedNorm054
public import LeanPool.Freely290.Candidate27NormalizedNorm330
public import LeanPool.Freely290.Candidate27NormalizedNorm004
public import LeanPool.Freely290.DetSeventyFourNaturalPair
public import LeanPool.Freely290.PeriodicWordWindow

/-! # Candidate 27 radical word 1980 d54 d330 d4

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for candidate 27 radical word 1980 d 54 d 330 d 4 criterion. -/
def candidate27RadicalWord1980D54D330D4Criterion :=
  ((packedCandidate27OrdinaryCriterion054.union packedCandidate27OrdinaryCriterion330
        (P := 1980) (by decide) (by decide)).union
    candidate27OrdinaryCriterion004 (P := 1980) (by decide) (by decide))
private def candidate27RadicalWord1980D54D330D4Part0 :=
  freelyPackedNat%[
      0x8040201008040201008040201008,
      0x0402010080402010080402010080402010080402010080402010080402010080,
      0x4020100804020100804020100804020100804020100804020100804020100804,
      0x0201008040201008040201008040201008040201008040201008040201008040,
      0x2010080402010080402010080402010080402010080402010080402010080402,
      0x0100804020100804020100804020100804020100804020100804020100804020,
      0x1008040201008040201008040201008040201008040201008040201008040201,
      0x0080402010080402010080402010080402010080402010080402010080402010,
      0x0804020100804020100804020100804020100804020100804020100804020100,
      0x8040201008040201008040201008040201008040201008040201008040201008,
      0x0402010080402010080402010080402010080402010080402010080402010080,
      0x4020100804020100804020100804020100804020100804020100804020100804,
      0x0201008040201008040201008040201008040201008040201008040201008040,
      0x2010080402010080402010080402010080402010080402010080402010080402,
      0x0100804020100804020100804020100804020100804020100804020100804020,
      0x1008040201008040201008040201008040201008040201008040201008040201
    ]
private theorem candidate27RadicalWord1980D54D330D4Part0Valid (r : Fin 3960) :
    candidate27RadicalWord1980D54D330D4Part0.testBit r.val =
      packedCandidate27OrdinaryCriterion054.good (1369 * (r.val : ℤ)) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord1980D54D330D4Part0) (small :=
      candidate27NormalizedNorm054Word) (width := 9) (limit := 3960) (by decide)
      (by decide +kernel) (by decide +kernel) r.val r.isLt]
  exact candidate27NormalizedNorm054Valid r.val
private def candidate27RadicalWord1980D54D330D4Part1 :=
  freelyPackedNat%[
      0x20804900820124024804100920124,
      0x0248041008201040248041009201240208049009201240208041008201240208,
      0x0490092010402480490092010402080410092010402480490082012402480490,
      0x0820104020804900820124024804100920124024804100820104024804100920,
      0x1240208049009201240208041008201240208049009201040248049009201040,
      0x2080410092010402480490082012402480490082010402080490082012402480,
      0x4100920124024804100820104024804100920124020804900920124020804100,
      0x8201240208049009201040248049009201040208041009201040248049008201,
      0x2402480490082010402080490082012402480410092012402480410082010402,
      0x4804100920124020804900920124020804100820124020804900920104024804,
      0x9009201040208041009201040248049008201240248049008201040208049008,
      0x2012402480410092012402480410082010402480410092012402080490092012,
      0x4020804100820124020804900920104024804900920104020804100920104024,
      0x8049008201240248049008201040208049008201240248041009201240248041,
      0x0082010402480410092012402080490092012402080410082012402080490092,
      0x0104024804900920104020804100920104024804900820124024804900820104
    ]
private theorem candidate27RadicalWord1980D54D330D4Part1Valid (r : Fin 3960) :
    candidate27RadicalWord1980D54D330D4Part1.testBit r.val =
      packedCandidate27OrdinaryCriterion330.good (1369 * (r.val : ℤ)) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord1980D54D330D4Part1) (small :=
      candidate27NormalizedNorm330Word) (width := 165) (limit := 3960) (by decide)
      (by decide +kernel) (by decide +kernel) r.val r.isLt]
  exact candidate27NormalizedNorm330Valid r.val
private def candidate27RadicalWord1980D54D330D4Part2 :=
  freelyPackedNat%[
      0x999999999999999999999999999999,
      15 × 0x9999999999999999999999999999999999999999999999999999999999999999
    ]
private theorem candidate27RadicalWord1980D54D330D4Part2Valid (r : Fin 3960) :
    candidate27RadicalWord1980D54D330D4Part2.testBit r.val =
      candidate27OrdinaryCriterion004.good (1369 * (r.val : ℤ)) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord1980D54D330D4Part2) (small :=
      candidate27NormalizedNorm004Word) (width := 4) (limit := 3960) (by decide)
      (by decide +kernel) (by decide +kernel) r.val r.isLt]
  exact candidate27NormalizedNorm004Valid r.val
/-- The packed integer data used for candidate 27 radical word 1980 d 54 d 330 d 4 doubled. -/
def candidate27RadicalWord1980D54D330D4Doubled :=
  freelyPackedNat%[
      0x9b99ddb999b99fdbbd99d9d9bb99bd,
      0x9fdb9d9999f9b9d9bd9ddb999b99fdbb999d9d9bb99bd9f9b9d9999f9bbd9b99,
      0xddb999b99ddbbd99d9d9bb999d9f9b9d9999f9b9d9bd9ddb999b99fdbbd99d9d,
      0x9bb999d9f9b9d9999f9bbd9bd9ddb999b99fdbbd99d9d9bb999d9fdb9d9999f9,
      0xbbd9b99ddb999b99fdbb999d9d9bb99bd9f9b9d9999f9b9d9bd9ddb999b99ddb,
      0xb999d9d9bb999d9fdb9d9999f9bbd9bd9ddb999b99ddbb999d9d9bb99bd9fdb9,
      0xd9999f9bbd9bd9ddb999b99ddbbd99d9d9bb99bd9f9b9d9999f9bbd9b99ddb99,
      0x9b99fdbb999d9d9bb999d9fdb9d9999f9b9d9b99ddb999b99ddbbd99d9d9bb99,
      0xbd9fdb9d9999f9b9d9b99ddb999b99fdbbd99d9d9bb99bd9fdb9d9999f9b9d9b,
      0xd9ddb999b99fdbb999d9d9bb99bd9f9b9d9999f9bbd9b99ddb999b99ddbbd99d,
      0x9d9bb999d9f9b9d9999f9b9d9bd9ddb999b99fdbbd99d9d9bb999d9f9b9d9999,
      0xf9bbd9bd9ddb999b99fdbbd99d9d9bb999d9fdb9d9999f9bbd9b99ddb999b99f,
      0xdbb999d9d9bb99bd9f9b9d9999f9b9d9bd9ddb999b99ddbb999d9d9bb999d9fd,
      0xb9d9999f9bbd9bd9ddb999b99ddbb999d9d9bb99bd9fdb9d9999f9bbd9bd9ddb,
      0x999b99ddbbd99d9d9bb99bd9f9b9d9999f9bbd9b99ddb999b99fdbb999d9d9bb,
      0x999d9fdb9d9999f9b9d9b99ddb999b99ddbbd99d9d9bb99bd9fdb9d9999f9b9d
    ]
theorem candidate27RadicalWord1980D54D330D4Values (r : Fin 3960) :
    candidate27RadicalWord1980D54D330D4Doubled.testBit r.val =
      candidate27RadicalWord1980D54D330D4Criterion.good (1369 * (r.val : ℤ)) :=
  by
  rw [show
        candidate27RadicalWord1980D54D330D4Doubled =
          candidate27RadicalWord1980D54D330D4Part0 |||
              candidate27RadicalWord1980D54D330D4Part1 |||
            candidate27RadicalWord1980D54D330D4Part2
        by decide +kernel,
      Nat.testBit_or, Nat.testBit_or, candidate27RadicalWord1980D54D330D4Part0Valid r,
      candidate27RadicalWord1980D54D330D4Part1Valid r,
      candidate27RadicalWord1980D54D330D4Part2Valid r];
    rfl
private def candidate27RadicalWord1980D54D330D4Except4 :=
  freelyPackedNat%[
      0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
      7 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
    ]
private theorem candidate27RadicalWord1980D54D330D4Except4Valid (r : Fin 1980) :
    candidate27RadicalWord1980D54D330D4Except4.testBit r.val = decide (r.val % 4 ≠ 0) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord1980D54D330D4Except4) (small :=
      0xe) (width := 4) (limit := 1980) (by decide) (by decide +kernel)
      (by decide +kernel) r.val r.isLt]
  exact
    (by decide +kernel : ∀ v : Fin 4, (0xe : ℕ).testBit v.val = decide (v.val ≠ 0))
      ⟨r.val % 4, Nat.mod_lt _ (by decide)⟩
private def candidate27RadicalWord1980D54D330D4Except9 :=
  freelyPackedNat%[
      0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff,
      0x7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7,
      0xfbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7f,
      0xbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fb,
      0xfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbf,
      0xdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfd,
      0xfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdf,
      0xeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe
    ]
private theorem candidate27RadicalWord1980D54D330D4Except9Valid (r : Fin 1980) :
    candidate27RadicalWord1980D54D330D4Except9.testBit r.val = decide (r.val % 9 ≠ 0) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord1980D54D330D4Except9) (small :=
      0x1fe) (width := 9) (limit := 1980) (by decide) (by decide +kernel)
      (by decide +kernel) r.val r.isLt]
  exact
    (by decide +kernel : ∀ v : Fin 9, (0x1fe : ℕ).testBit v.val = decide (v.val ≠ 0))
      ⟨r.val % 9, Nat.mod_lt _ (by decide)⟩
/-- The packed integer data used for candidate 27 radical word 1980 d 54 d 330 d 4 required. -/
def candidate27RadicalWord1980D54D330D4Required :=
  freelyPackedNat%[
      0xee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee,
      0x6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6,
      0xeaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6e,
      0xaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6ea,
      0xeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eae,
      0xceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaec,
      0xeeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaece,
      0xeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaecee
    ]
theorem candidate27RadicalWord1980D54D330D4Guard (r : Fin 1980) :
    candidate27RadicalWord1980D54D330D4Required.testBit r.val =
      (decide (r.val % 4 ≠ 0) && decide (r.val % 9 ≠ 0)) :=
  by
  rw [show
      candidate27RadicalWord1980D54D330D4Required =
        candidate27RadicalWord1980D54D330D4Except4 &&&
          candidate27RadicalWord1980D54D330D4Except9
      by decide +kernel,
    Nat.testBit_and, candidate27RadicalWord1980D54D330D4Except4Valid r,
    candidate27RadicalWord1980D54D330D4Except9Valid r]

end Freely290
