/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27NormalizedNorm910
public import LeanPool.Freely290.Candidate27NormalizedNorm004
public import LeanPool.Freely290.DetSeventyFourNaturalPair
public import LeanPool.Freely290.PeriodicWordWindow

/-! # Candidate 27 radical word 1820 d910 d4

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for candidate 27 radical word 1820 d 910 d 4 criterion. -/
def candidate27RadicalWord1820D910D4Criterion :=
  (packedCandidate27OrdinaryCriterion910.union candidate27OrdinaryCriterion004 (P := 1820)
    (by decide) (by decide))
private def candidate27RadicalWord1820D910D4Part0 :=
  freelyPackedNat%[
      0x4b2a5011881e50,
      0xd2a7852c08e44d286952ca9e046203953489614e2271034a9e54b0a5913880a5,
      0x0f227853808e4452a6913ca9444f223943ca9654a023103ca1a54f0a5811c89a,
      0x50d2a5953c08c4072a6912c29c44e206953ca9614b2271014a1e44f0a7011c88,
      0xa54d227952889e447287952ca940462079434a9e14b0239134a1a54b2a781188,
      0x0e54d225853889c40d2a7952c29644e202943c89e14e0239114a9a44f2a5113c,
      0x88e50f2a5952808c40f286953c2960472269434a9654f023101ca9a44b0a7113,
      0x881a54f2a5852c89c405287913c29c047222953489e54a227911ca1e54b2a501,
      0x1881e50d2a7852c08e44d286952ca9e046203953489614e2271034a9e54b0a59,
      0x13880a50f227853808e4452a6913ca9444f223943ca9654a023103ca1a54f0a5,
      0x811c89a50d2a5953c08c4072a6912c29c44e206953ca9614b2271014a1e44f0a,
      0x7011c88a54d227952889e447287952ca940462079434a9e14b0239134a1a54b2,
      0xa7811880e54d225853889c40d2a7952c29644e202943c89e14e0239114a9a44f,
      0x2a5113c88e50f2a5952808c40f286953c2960472269434a9654f023101ca9a44,
      0xb0a7113881a54f2a5852c89c405287913c29c047222953489e54a227911ca1e5
    ]
private theorem candidate27RadicalWord1820D910D4Part0Valid (r : Fin 3640) :
    candidate27RadicalWord1820D910D4Part0.testBit r.val =
      packedCandidate27OrdinaryCriterion910.good (1369 * (r.val : ℤ)) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord1820D910D4Part0) (small :=
      candidate27NormalizedNorm910Word) (width := 455) (limit := 3640) (by decide)
      (by decide +kernel) (by decide +kernel) r.val r.isLt]
  exact candidate27NormalizedNorm910Valid r.val
private def candidate27RadicalWord1820D910D4Part1 :=
  freelyPackedNat%[
      0x99999999999999,
      14 × 0x9999999999999999999999999999999999999999999999999999999999999999
    ]
private theorem candidate27RadicalWord1820D910D4Part1Valid (r : Fin 3640) :
    candidate27RadicalWord1820D910D4Part1.testBit r.val =
      candidate27OrdinaryCriterion004.good (1369 * (r.val : ℤ)) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord1820D910D4Part1) (small :=
      candidate27NormalizedNorm004Word) (width := 4) (limit := 3640) (by decide)
      (by decide +kernel) (by decide +kernel) r.val r.isLt]
  exact candidate27NormalizedNorm004Valid r.val
/-- The packed integer data used for candidate 27 radical word 1820 d 910 d 4 doubled. -/
def candidate27RadicalWord1820D910D4Doubled :=
  freelyPackedNat%[
      0xdbbbd999999fd9,
      0xdbbf9dbd99fdddb9f9dbdb9f9dfb9b9dbd99f9dfbbf99bdb9fddb9bd99b999bd,
      0x9fbbf9db999fdddbbf99bdb9dddfbbb9dbdb9fddb9bb99bdb9bddf9bd999d99b,
      0xd9dbbd9dbd99dd9fbbf99bdb9dddfb9f9dbdb9f9dbbbf999db9fddf9bf999d99,
      0xbdddbbf9db999fddfb9f9dbdb9d9dfb9f9dbdb9f9db9bb99bdb9bddbbbf99999,
      0x9fdddbbd9db999dd9dbbf9dbdb9fddfb9b9dbd99f9df9bb999db9bddfbbd99bd,
      0x99fd9fbbd9db999dd9fb9f9dbdb9f9dfbbf9dbdb9fddf9bb999db9bddb9bf99b,
      0x999bddfbbd9dbd99dd9db9f99bdb9d9dfbbb9dbd99fddbbbf999db9fddbbbd99,
      0x9999fd9dbbf9dbd99fdddb9f9dbdb9f9dfb9b9dbd99f9dfbbf99bdb9fddb9bd9,
      0x9b999bd9fbbf9db999fdddbbf99bdb9dddfbbb9dbdb9fddb9bb99bdb9bddf9bd,
      0x999d99bd9dbbd9dbd99dd9fbbf99bdb9dddfb9f9dbdb9f9dbbbf999db9fddf9b,
      0xf999d99bdddbbf9db999fddfb9f9dbdb9d9dfb9f9dbdb9f9db9bb99bdb9bddbb,
      0xbf999999fdddbbd9db999dd9dbbf9dbdb9fddfb9b9dbd99f9df9bb999db9bddf,
      0xbbd99bd99fd9fbbd9db999dd9fb9f9dbdb9f9dfbbf9dbdb9fddf9bb999db9bdd,
      0xb9bf99b999bddfbbd9dbd99dd9db9f99bdb9d9dfbbb9dbd99fddbbbf999db9fd
    ]
theorem candidate27RadicalWord1820D910D4Values (r : Fin 3640) :
    candidate27RadicalWord1820D910D4Doubled.testBit r.val =
      candidate27RadicalWord1820D910D4Criterion.good (1369 * (r.val : ℤ)) :=
  by
  rw [show
        candidate27RadicalWord1820D910D4Doubled =
          candidate27RadicalWord1820D910D4Part0 ||| candidate27RadicalWord1820D910D4Part1
        by decide +kernel,
      Nat.testBit_or, candidate27RadicalWord1820D910D4Part0Valid r,
      candidate27RadicalWord1820D910D4Part1Valid r];
    rfl
private def candidate27RadicalWord1820D910D4Except4 :=
  freelyPackedNat%[
      0xeeeeeee,
      7 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
    ]
private theorem candidate27RadicalWord1820D910D4Except4Valid (r : Fin 1820) :
    candidate27RadicalWord1820D910D4Except4.testBit r.val = decide (r.val % 4 ≠ 0) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord1820D910D4Except4) (small := 0xe)
      (width := 4) (limit := 1820) (by decide) (by decide +kernel) (by decide +kernel)
      r.val r.isLt]
  exact
    (by decide +kernel : ∀ v : Fin 4, (0xe : ℕ).testBit v.val = decide (v.val ≠ 0))
      ⟨r.val % 4, Nat.mod_lt _ (by decide)⟩
/-- The packed integer data used for candidate 27 radical word 1820 d 910 d 4 required. -/
def candidate27RadicalWord1820D910D4Required :=
  freelyPackedNat%[
      0xeeeeeee,
      7 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
    ]
theorem candidate27RadicalWord1820D910D4Guard (r : Fin 1820) :
    candidate27RadicalWord1820D910D4Required.testBit r.val = (decide (r.val % 4 ≠ 0)) :=
  by
  rw [show
      candidate27RadicalWord1820D910D4Required = candidate27RadicalWord1820D910D4Except4
      by decide +kernel,
    candidate27RadicalWord1820D910D4Except4Valid r]

end Freely290
