/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27NormalizedNorm1430
public import LeanPool.Freely290.Candidate27NormalizedNorm004
public import LeanPool.Freely290.DetSeventyFourNaturalPair
public import LeanPool.Freely290.PeriodicWordWindow

/-! # Candidate 27 radical word 2860 d1430 d4

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for candidate 27 radical word 2860 d 1430 d 4 criterion. -/
def candidate27RadicalWord2860D1430D4Criterion :=
  (packedCandidate27OrdinaryCriterion1430.union candidate27OrdinaryCriterion004 (P :=
    2860) (by decide) (by decide))
private def candidate27RadicalWord2860D1430D4Part0 :=
  freelyPackedNat%[
      0x4b0a5011880a50d2258528,
      0x08c405286952c294046202943489614a0231014a1a44b0a5011880a50d225852,
      0x808c405286952c2940462029434a9614a0231014a1a54b0a5011880a50d22585,
      0x2808c405286952c2940462029434a9614a0231014a1a44b0a5011880a50d2a58,
      0x52808c405286912c294046202943489614a0231014a1a44b0a5011880a50d2a5,
      0x852808c405286952c2940462029434a9614a0231014a1a44b0a5011880a50d2a,
      0x5852808c405286952c294046202943489614a0231014a1a54b0a5011880a50d2,
      0x25852808c405286912c294046202943489614a0231014a1a54b0a5011880a50d,
      0x2a5852808c405286952c294046202943489614a0231014a1a54b0a5011880a50,
      0xd2a5852808c405286912c2940462029434a9614a0231014a1a44b0a5011880a5,
      0x0d225852808c405286912c2940462029434a9614a0231014a1a54b0a5011880a,
      0x50d2a5852808c405286912c2940462029434a9614a0231014a1a54b0a5011880,
      0xa50d225852808c405286952c294046202943489614a0231014a1a44b0a501188,
      0x0a50d225852808c405286952c2940462029434a9614a0231014a1a54b0a50118,
      0x80a50d225852808c405286952c2940462029434a9614a0231014a1a44b0a5011,
      0x880a50d2a5852808c405286912c294046202943489614a0231014a1a44b0a501,
      0x1880a50d2a5852808c405286952c2940462029434a9614a0231014a1a44b0a50,
      0x11880a50d2a5852808c405286952c294046202943489614a0231014a1a54b0a5,
      0x011880a50d225852808c405286912c294046202943489614a0231014a1a54b0a,
      0x5011880a50d2a5852808c405286952c294046202943489614a0231014a1a54b0,
      0xa5011880a50d2a5852808c405286912c2940462029434a9614a0231014a1a44b,
      0x0a5011880a50d225852808c405286912c2940462029434a9614a0231014a1a54,
      0xb0a5011880a50d2a5852808c405286912c2940462029434a9614a0231014a1a5
    ]
private theorem candidate27RadicalWord2860D1430D4Part0Valid (r : Fin 5720) :
    candidate27RadicalWord2860D1430D4Part0.testBit r.val =
      packedCandidate27OrdinaryCriterion1430.good (1369 * (r.val : ℤ)) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord2860D1430D4Part0) (small :=
      candidate27NormalizedNorm1430Word) (width := 715) (limit := 5720) (by decide)
      (by decide +kernel) (by decide +kernel) r.val r.isLt]
  exact candidate27NormalizedNorm1430Valid r.val
private def candidate27RadicalWord2860D1430D4Part1 :=
  freelyPackedNat%[
      0x9999999999999999999999,
      22 × 0x9999999999999999999999999999999999999999999999999999999999999999
    ]
private theorem candidate27RadicalWord2860D1430D4Part1Valid (r : Fin 5720) :
    candidate27RadicalWord2860D1430D4Part1.testBit r.val =
      candidate27OrdinaryCriterion004.good (1369 * (r.val : ℤ)) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord2860D1430D4Part1) (small :=
      candidate27NormalizedNorm004Word) (width := 4) (limit := 5720) (by decide)
      (by decide +kernel) (by decide +kernel) r.val r.isLt]
  exact candidate27NormalizedNorm004Valid r.val
/-- The packed integer data used for candidate 27 radical word 2860 d 1430 d 4 doubled. -/
def candidate27RadicalWord2860D1430D4Doubled :=
  freelyPackedNat%[
      0xdb9bd999999bd9dbbd9db9,
      0x99dd9db9f9dbdb9d9dfb9b9dbd99f9db9bb999db9bddb9bd999999bd9dbbd9db,
      0x999dd9db9f9dbdb9d9dfb9b9dbdb9f9db9bb999db9bddb9bd999999bd9dbbd9d,
      0xb999dd9db9f9dbdb9d9dfb9b9dbdb9f9db9bb999db9bddb9bd999999bd9dbbd9,
      0xdb999dd9db9f99bdb9d9dfb9b9dbd99f9db9bb999db9bddb9bd999999bd9dbbd,
      0x9db999dd9db9f9dbdb9d9dfb9b9dbdb9f9db9bb999db9bddb9bd999999bd9dbb,
      0xd9db999dd9db9f9dbdb9d9dfb9b9dbd99f9db9bb999db9bddb9bd999999bd9db,
      0xbd9db999dd9db9f99bdb9d9dfb9b9dbd99f9db9bb999db9bddb9bd999999bd9d,
      0xbbd9db999dd9db9f9dbdb9d9dfb9b9dbd99f9db9bb999db9bddb9bd999999bd9,
      0xdbbd9db999dd9db9f99bdb9d9dfb9b9dbdb9f9db9bb999db9bddb9bd999999bd,
      0x9dbbd9db999dd9db9f99bdb9d9dfb9b9dbdb9f9db9bb999db9bddb9bd999999b,
      0xd9dbbd9db999dd9db9f99bdb9d9dfb9b9dbdb9f9db9bb999db9bddb9bd999999,
      0xbd9dbbd9db999dd9db9f9dbdb9d9dfb9b9dbd99f9db9bb999db9bddb9bd99999,
      0x9bd9dbbd9db999dd9db9f9dbdb9d9dfb9b9dbdb9f9db9bb999db9bddb9bd9999,
      0x99bd9dbbd9db999dd9db9f9dbdb9d9dfb9b9dbdb9f9db9bb999db9bddb9bd999,
      0x999bd9dbbd9db999dd9db9f99bdb9d9dfb9b9dbd99f9db9bb999db9bddb9bd99,
      0x9999bd9dbbd9db999dd9db9f9dbdb9d9dfb9b9dbdb9f9db9bb999db9bddb9bd9,
      0x99999bd9dbbd9db999dd9db9f9dbdb9d9dfb9b9dbd99f9db9bb999db9bddb9bd,
      0x999999bd9dbbd9db999dd9db9f99bdb9d9dfb9b9dbd99f9db9bb999db9bddb9b,
      0xd999999bd9dbbd9db999dd9db9f9dbdb9d9dfb9b9dbd99f9db9bb999db9bddb9,
      0xbd999999bd9dbbd9db999dd9db9f99bdb9d9dfb9b9dbdb9f9db9bb999db9bddb,
      0x9bd999999bd9dbbd9db999dd9db9f99bdb9d9dfb9b9dbdb9f9db9bb999db9bdd,
      0xb9bd999999bd9dbbd9db999dd9db9f99bdb9d9dfb9b9dbdb9f9db9bb999db9bd
    ]
theorem candidate27RadicalWord2860D1430D4Values (r : Fin 5720) :
    candidate27RadicalWord2860D1430D4Doubled.testBit r.val =
      candidate27RadicalWord2860D1430D4Criterion.good (1369 * (r.val : ℤ)) :=
  by
  rw [show
        candidate27RadicalWord2860D1430D4Doubled =
          candidate27RadicalWord2860D1430D4Part0 |||
            candidate27RadicalWord2860D1430D4Part1
        by decide +kernel,
      Nat.testBit_or, candidate27RadicalWord2860D1430D4Part0Valid r,
      candidate27RadicalWord2860D1430D4Part1Valid r];
    rfl
private def candidate27RadicalWord2860D1430D4Except4 :=
  freelyPackedNat%[
      0xeeeeeeeeeee,
      11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
    ]
private theorem candidate27RadicalWord2860D1430D4Except4Valid (r : Fin 2860) :
    candidate27RadicalWord2860D1430D4Except4.testBit r.val = decide (r.val % 4 ≠ 0) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord2860D1430D4Except4) (small := 0xe)
      (width := 4) (limit := 2860) (by decide) (by decide +kernel) (by decide +kernel)
      r.val r.isLt]
  exact
    (by decide +kernel : ∀ v : Fin 4, (0xe : ℕ).testBit v.val = decide (v.val ≠ 0))
      ⟨r.val % 4, Nat.mod_lt _ (by decide)⟩
/-- The packed integer data used for candidate 27 radical word 2860 d 1430 d 4 required. -/
def candidate27RadicalWord2860D1430D4Required :=
  freelyPackedNat%[
      0xeeeeeeeeeee,
      11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
    ]
theorem candidate27RadicalWord2860D1430D4Guard (r : Fin 2860) :
    candidate27RadicalWord2860D1430D4Required.testBit r.val = (decide (r.val % 4 ≠ 0)) :=
  by
  rw [show
      candidate27RadicalWord2860D1430D4Required = candidate27RadicalWord2860D1430D4Except4
      by decide +kernel,
    candidate27RadicalWord2860D1430D4Except4Valid r]

end Freely290
