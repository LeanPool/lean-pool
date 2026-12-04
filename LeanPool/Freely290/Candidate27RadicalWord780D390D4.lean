/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27NormalizedNorm390
public import LeanPool.Freely290.Candidate27NormalizedNorm004
public import LeanPool.Freely290.DetSeventyFourNaturalPair
public import LeanPool.Freely290.PeriodicWordWindow

/-! # Candidate 27 radical word 780 d390 d4

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for candidate 27 radical word 780 d 390 d 4 criterion. -/
def candidate27RadicalWord780D390D4Criterion :=
  (packedCandidate27OrdinaryCriterion390.union candidate27OrdinaryCriterion004 (P := 780)
    (by decide) (by decide))
private def candidate27RadicalWord780D390D4Part0 :=
  freelyPackedNat%[
      0x4b0a74,
      0x13c82e50d225956908c64d2c7b5bc6964c6212d534a9614e827905ca1a44b2ad,
      0x2118c9a58f6b78d2c98c425aa6952c29d04f20b943489655a4231934b1ed6f1a,
      0x5931884b54d2a5853a09e417286912cab4846326963dade34b2631096a9a54b0,
      0xa7413c82e50d225956908c64d2c7b5bc6964c6212d534a9614e827905ca1a44b,
      0x2ad2118c9a58f6b78d2c98c425aa6952c29d04f20b943489655a4231934b1ed6,
      0xf1a5931884b54d2a5853a09e417286912cab4846326963dade34b2631096a9a5
    ]
private theorem candidate27RadicalWord780D390D4Part0Valid (r : Fin 1560) :
    candidate27RadicalWord780D390D4Part0.testBit r.val =
      packedCandidate27OrdinaryCriterion390.good (1369 * (r.val : ℤ)) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord780D390D4Part0) (small :=
      candidate27NormalizedNorm390Word) (width := 195) (limit := 1560) (by decide)
      (by decide +kernel) (by decide +kernel) r.val r.isLt]
  exact candidate27NormalizedNorm390Valid r.val
private def candidate27RadicalWord780D390D4Part1 :=
  freelyPackedNat%[
      0x999999,
      6 × 0x9999999999999999999999999999999999999999999999999999999999999999
    ]
private theorem candidate27RadicalWord780D390D4Part1Valid (r : Fin 1560) :
    candidate27RadicalWord780D390D4Part1.testBit r.val =
      candidate27OrdinaryCriterion004.good (1369 * (r.val : ℤ)) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord780D390D4Part1) (small :=
      candidate27NormalizedNorm004Word) (width := 4) (limit := 1560) (by decide)
      (by decide +kernel) (by decide +kernel) r.val r.isLt]
  exact candidate27NormalizedNorm004Valid r.val
/-- The packed integer data used for candidate 27 radical word 780 d 390 d 4 doubled. -/
def candidate27RadicalWord780D390D4Doubled :=
  freelyPackedNat%[
      0xdb9bfd,
      0x9bd9bfd9dbbd9df999dfddbdfbdbdf9fddfb9bddbdb9f9df9bf99ddb9bddbbbd,
      0xb999d9bd9ffbf9dbd99ddbdbbf9dbdb9d9dfb9b9dbd99fddbdbb99bdb9fdff9b,
      0xd9b999dbdddbbd9dbb99fd9fb9f99bdbbd9dfbbf9fbdbdfbdbbfb999fb9bddb9,
      0xbfd9bd9bfd9dbbd9df999dfddbdfbdbdf9fddfb9bddbdb9f9df9bf99ddb9bddb,
      0xbbdb999d9bd9ffbf9dbd99ddbdbbf9dbdb9d9dfb9b9dbd99fddbdbb99bdb9fdf,
      0xf9bd9b999dbdddbbd9dbb99fd9fb9f99bdbbd9dfbbf9fbdbdfbdbbfb999fb9bd
    ]
theorem candidate27RadicalWord780D390D4Values (r : Fin 1560) :
    candidate27RadicalWord780D390D4Doubled.testBit r.val =
      candidate27RadicalWord780D390D4Criterion.good (1369 * (r.val : ℤ)) :=
  by
  rw [show
        candidate27RadicalWord780D390D4Doubled =
          candidate27RadicalWord780D390D4Part0 ||| candidate27RadicalWord780D390D4Part1
        by decide +kernel,
      Nat.testBit_or, candidate27RadicalWord780D390D4Part0Valid r,
      candidate27RadicalWord780D390D4Part1Valid r];
    rfl
private def candidate27RadicalWord780D390D4Except4 :=
  freelyPackedNat%[
      0xeee,
      3 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
    ]
private theorem candidate27RadicalWord780D390D4Except4Valid (r : Fin 780) :
    candidate27RadicalWord780D390D4Except4.testBit r.val = decide (r.val % 4 ≠ 0) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord780D390D4Except4) (small := 0xe)
      (width := 4) (limit := 780) (by decide) (by decide +kernel) (by decide +kernel)
      r.val r.isLt]
  exact
    (by decide +kernel : ∀ v : Fin 4, (0xe : ℕ).testBit v.val = decide (v.val ≠ 0))
      ⟨r.val % 4, Nat.mod_lt _ (by decide)⟩
/-- The packed integer data used for candidate 27 radical word 780 d 390 d 4 required. -/
def candidate27RadicalWord780D390D4Required :=
  freelyPackedNat%[
      0xeee,
      3 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
    ]
theorem candidate27RadicalWord780D390D4Guard (r : Fin 780) :
    candidate27RadicalWord780D390D4Required.testBit r.val = (decide (r.val % 4 ≠ 0)) := by
  rw [show
      candidate27RadicalWord780D390D4Required = candidate27RadicalWord780D390D4Except4 by
      decide +kernel,
    candidate27RadicalWord780D390D4Except4Valid r]

end Freely290
