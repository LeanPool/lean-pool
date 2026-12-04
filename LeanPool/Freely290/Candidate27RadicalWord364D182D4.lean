/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27NormalizedNorm182
public import LeanPool.Freely290.Candidate27NormalizedNorm004
public import LeanPool.Freely290.DetSeventyFourNaturalPair
public import LeanPool.Freely290.PeriodicWordWindow

/-! # Candidate 27 radical word 364 d182 d4

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for candidate 27 radical word 364 d 182 d 4 criterion. -/
def candidate27RadicalWord364D182D4Criterion :=
  (packedCandidate27OrdinaryCriterion182.union candidate27OrdinaryCriterion004 (P := 364)
    (by decide) (by decide))
private def candidate27RadicalWord364D182D4Part0 :=
  freelyPackedNat%[
      0x41224001081440d023000c082448002102881a0460018104890004,
      0x205103408c003020912000840a2068118006041224001081440d023000c08244,
      0x8002102881a0460018104890004205103408c003020912000840a20681180060
    ]
private theorem candidate27RadicalWord364D182D4Part0Valid (r : Fin 728) :
    candidate27RadicalWord364D182D4Part0.testBit r.val =
      packedCandidate27OrdinaryCriterion182.good (1369 * (r.val : ℤ)) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord364D182D4Part0) (small :=
      candidate27NormalizedNorm182Word) (width := 91) (limit := 728) (by decide)
      (by decide +kernel) (by decide +kernel) r.val r.isLt]
  exact candidate27NormalizedNorm182Valid r.val
private def candidate27RadicalWord364D182D4Part1 :=
  freelyPackedNat%[
      0x999999999999999999999999999999999999999999999999999999,
      2 × 0x9999999999999999999999999999999999999999999999999999999999999999
    ]
private theorem candidate27RadicalWord364D182D4Part1Valid (r : Fin 728) :
    candidate27RadicalWord364D182D4Part1.testBit r.val =
      candidate27OrdinaryCriterion004.good (1369 * (r.val : ℤ)) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord364D182D4Part1) (small :=
      candidate27NormalizedNorm004Word) (width := 4) (limit := 728) (by decide)
      (by decide +kernel) (by decide +kernel) r.val r.isLt]
  exact candidate27NormalizedNorm004Valid r.val
/-- The packed integer data used for candidate 27 radical word 364 d 182 d 4 doubled. -/
def candidate27RadicalWord364D182D4Doubled :=
  freelyPackedNat%[
      0xd9bbd999999dd9d9bb999d99bdd999b99b999b9df999999d99999d,
      0xb9d99bd99d99b9b999b9999d9bb9f999999f9d9bbd999999dd9d9bb999d99bdd,
      0x999b99b999b9df999999d99999db9d99bd99d99b9b999b9999d9bb9f999999f9
    ]
theorem candidate27RadicalWord364D182D4Values (r : Fin 728) :
    candidate27RadicalWord364D182D4Doubled.testBit r.val =
      candidate27RadicalWord364D182D4Criterion.good (1369 * (r.val : ℤ)) :=
  by
  rw [show
        candidate27RadicalWord364D182D4Doubled =
          candidate27RadicalWord364D182D4Part0 ||| candidate27RadicalWord364D182D4Part1
        by decide +kernel,
      Nat.testBit_or, candidate27RadicalWord364D182D4Part0Valid r,
      candidate27RadicalWord364D182D4Part1Valid r];
    rfl
private def candidate27RadicalWord364D182D4Except4 :=
  freelyPackedNat%[
      0xeeeeeeeeeeeeeeeeeeeeeeeeeee,
      0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
    ]
private theorem candidate27RadicalWord364D182D4Except4Valid (r : Fin 364) :
    candidate27RadicalWord364D182D4Except4.testBit r.val = decide (r.val % 4 ≠ 0) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord364D182D4Except4) (small := 0xe)
      (width := 4) (limit := 364) (by decide) (by decide +kernel) (by decide +kernel)
      r.val r.isLt]
  exact
    (by decide +kernel : ∀ v : Fin 4, (0xe : ℕ).testBit v.val = decide (v.val ≠ 0))
      ⟨r.val % 4, Nat.mod_lt _ (by decide)⟩
/-- The packed integer data used for candidate 27 radical word 364 d 182 d 4 required. -/
def candidate27RadicalWord364D182D4Required :=
  freelyPackedNat%[
      0xeeeeeeeeeeeeeeeeeeeeeeeeeee,
      0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
    ]
theorem candidate27RadicalWord364D182D4Guard (r : Fin 364) :
    candidate27RadicalWord364D182D4Required.testBit r.val = (decide (r.val % 4 ≠ 0)) := by
  rw [show
      candidate27RadicalWord364D182D4Required = candidate27RadicalWord364D182D4Except4 by
      decide +kernel,
    candidate27RadicalWord364D182D4Except4Valid r]

end Freely290
