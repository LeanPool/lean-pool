/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.PackedWordLiteral

public import LeanPool.Freely290.SplitPrime28Depth64D5D33AllMaskData
public import LeanPool.Freely290.SplitPrimeDepthWord

/-! # Split prime 28 depth 64 d5 d33 all mask

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

private def splitPrime28Depth64D5D33AllMaskAtom0 (n : ℕ) : Bool :=
  oneOneTwoDepthThreePeriodic.good (19 * n)
private def splitPrime28Depth64D5D33AllMaskAtom0Word : ℕ :=
  (packedWordAppend 10560
    (packedWordAppend 5280
      (packedWordAppend 2640
        freelyPackedNat%[
            0xfbfffafefbfffbfefbff,
            10 × 0xfafefbfffbfefbfffafefbfffbfefbfffafefbfffbfefbfffafefbfffbfefbff
          ]
        freelyPackedNat%[
            0xfafefbfffbfefbfffafe,
            10 × 0xfbfffbfefbfffafefbfffbfefbfffafefbfffbfefbfffafefbfffbfefbfffafe
          ])
      (packedWordAppend 2640
        freelyPackedNat%[
            0xfbfffbfefbfffafefbff,
            10 × 0xfbfefbfffafefbfffbfefbfffafefbfffbfefbfffafefbfffbfefbfffafefbff
          ]
        freelyPackedNat%[
            0xfbfefbfffafefbfffbfe,
            10 × 0xfbfffafefbfffbfefbfffafefbfffbfefbfffafefbfffbfefbfffafefbfffbfe
          ]))
    (packedWordAppend 5280
      (packedWordAppend 2640
        freelyPackedNat%[
            0xfbfffafefbfffbfefbff,
            10 × 0xfafefbfffbfefbfffafefbfffbfefbfffafefbfffbfefbfffafefbfffbfefbff
          ]
        freelyPackedNat%[
            0xfafefbfffbfefbfffafe,
            10 × 0xfbfffbfefbfffafefbfffbfefbfffafefbfffbfefbfffafefbfffbfefbfffafe
          ])
      (packedWordAppend 2640
        freelyPackedNat%[
            0xfbfffbfefbfffafefbff,
            10 × 0xfbfefbfffafefbfffbfefbfffafefbfffbfefbfffafefbfffbfefbfffafefbff
          ]
        freelyPackedNat%[
            0xfbfefbfffafefbfffbfe,
            10 × 0xfbfffafefbfffbfefbfffafefbfffbfefbfffafefbfffbfefbfffafefbfffbfe
          ])))
private def splitPrime28Depth64D5D33AllMaskAtom0Small : ℕ :=
  0xfbfffafefbfffbfe
private theorem splitPrime28Depth64D5D33AllMaskAtom0Mod (n : ℕ) :
    splitPrime28Depth64D5D33AllMaskAtom0 (n % 64) =
      splitPrime28Depth64D5D33AllMaskAtom0 n :=
  by exact periodicGood_mul_mod oneOneTwoDepthThreePeriodic (by decide) 19 n
private theorem splitPrime28Depth64D5D33AllMaskAtom0Base :
    ∀ r : Fin 64,
      splitPrime28Depth64D5D33AllMaskAtom0Small.testBit r.val =
        splitPrime28Depth64D5D33AllMaskAtom0 r.val :=
  by decide +kernel
private theorem splitPrime28Depth64D5D33AllMaskAtom0Bit {j : ℕ} (hj : j < 21120) :
    splitPrime28Depth64D5D33AllMaskAtom0Word.testBit j =
      splitPrime28Depth64D5D33AllMaskAtom0 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime28Depth64D5D33AllMaskAtom0Word) (small :=
      splitPrime28Depth64D5D33AllMaskAtom0Small) (width := 64) (limit := 21120)
      (by decide) (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime28Depth64D5D33AllMaskAtom0Base ⟨j % 64, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime28Depth64D5D33AllMaskAtom0Mod j))

private def splitPrime28Depth64D5D33AllMaskAtom1 (n : ℕ) : Bool :=
  decide (((↑(19 * n) : ℤ) % 5) ∈ ([0, 2, 3] : List ℤ))
private def splitPrime28Depth64D5D33AllMaskAtom1Word : ℕ :=
  (packedWordAppend 10560
    (packedWordAppend 5280
      (packedWordAppend 2640
        freelyPackedNat%[
            0x6b5ad6b5ad6b5ad6b5ad,
            0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
            0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
            0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
            0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
            0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
            0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
            0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
            0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
            0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
            0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad
          ]
        freelyPackedNat%[
            0x6b5ad6b5ad6b5ad6b5ad,
            0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
            0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
            0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
            0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
            0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
            0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
            0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
            0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
            0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
            0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad
          ])
      (packedWordAppend 2640
        freelyPackedNat%[
            0x6b5ad6b5ad6b5ad6b5ad,
            0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
            0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
            0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
            0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
            0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
            0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
            0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
            0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
            0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
            0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad
          ]
        freelyPackedNat%[
            0x6b5ad6b5ad6b5ad6b5ad,
            0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
            0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
            0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
            0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
            0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
            0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
            0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
            0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
            0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
            0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad
          ]))
    (packedWordAppend 5280
      (packedWordAppend 2640
        freelyPackedNat%[
            0x6b5ad6b5ad6b5ad6b5ad,
            0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
            0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
            0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
            0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
            0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
            0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
            0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
            0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
            0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
            0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad
          ]
        freelyPackedNat%[
            0x6b5ad6b5ad6b5ad6b5ad,
            0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
            0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
            0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
            0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
            0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
            0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
            0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
            0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
            0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
            0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad
          ])
      (packedWordAppend 2640
        freelyPackedNat%[
            0x6b5ad6b5ad6b5ad6b5ad,
            0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
            0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
            0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
            0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
            0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
            0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
            0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
            0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
            0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
            0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad
          ]
        freelyPackedNat%[
            0x6b5ad6b5ad6b5ad6b5ad,
            0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
            0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
            0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
            0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
            0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
            0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
            0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
            0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
            0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
            0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad
          ])))
private def splitPrime28Depth64D5D33AllMaskAtom1Small : ℕ :=
  0xd
private theorem splitPrime28Depth64D5D33AllMaskAtom1Mod (n : ℕ) :
    splitPrime28Depth64D5D33AllMaskAtom1 (n % 5) =
      splitPrime28Depth64D5D33AllMaskAtom1 n :=
  by
  exact
    congrArg (fun x : ℤ ↦ decide (x ∈ ([0, 2, 3] : List ℤ)))
      (splitPrimeScaledMod (dvd_refl 5) 19 n)
private theorem splitPrime28Depth64D5D33AllMaskAtom1Base :
    ∀ r : Fin 5,
      splitPrime28Depth64D5D33AllMaskAtom1Small.testBit r.val =
        splitPrime28Depth64D5D33AllMaskAtom1 r.val :=
  by decide +kernel
private theorem splitPrime28Depth64D5D33AllMaskAtom1Bit {j : ℕ} (hj : j < 21120) :
    splitPrime28Depth64D5D33AllMaskAtom1Word.testBit j =
      splitPrime28Depth64D5D33AllMaskAtom1 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime28Depth64D5D33AllMaskAtom1Word) (small :=
      splitPrime28Depth64D5D33AllMaskAtom1Small) (width := 5) (limit := 21120) (by decide)
      (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime28Depth64D5D33AllMaskAtom1Base ⟨j % 5, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime28Depth64D5D33AllMaskAtom1Mod j))

private def splitPrime28Depth64D5D33AllMaskAtom2 (n : ℕ) : Bool :=
  decide
    (((↑(19 * n) : ℤ) % 33) ∈
      ([0, 1, 3, 4, 7, 9, 10, 12, 13, 15, 16, 19, 22, 25, 27, 28, 31] : List ℤ))
private def splitPrime28Depth64D5D33AllMaskAtom2Word : ℕ :=
  (packedWordAppend 10560
    (packedWordAppend 5280
      (packedWordAppend 2640
        freelyPackedNat%[
            0x69b69269b4db4934da6d,
            0xa49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da,
            0x6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934,
            0xda6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db49,
            0x34da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db,
            0x4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4,
            0xdb4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269,
            0xb4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b692,
            0x69b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b6,
            0x9269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369,
            0xb69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d3
          ]
        freelyPackedNat%[
            0x69b69269b4db4934da6d,
            0xa49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da,
            0x6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934,
            0xda6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db49,
            0x34da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db,
            0x4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4,
            0xdb4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269,
            0xb4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b692,
            0x69b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b6,
            0x9269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369,
            0xb69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d3
          ])
      (packedWordAppend 2640
        freelyPackedNat%[
            0x69b69269b4db4934da6d,
            0xa49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da,
            0x6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934,
            0xda6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db49,
            0x34da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db,
            0x4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4,
            0xdb4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269,
            0xb4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b692,
            0x69b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b6,
            0x9269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369,
            0xb69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d3
          ]
        freelyPackedNat%[
            0x69b69269b4db4934da6d,
            0xa49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da,
            0x6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934,
            0xda6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db49,
            0x34da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db,
            0x4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4,
            0xdb4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269,
            0xb4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b692,
            0x69b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b6,
            0x9269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369,
            0xb69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d3
          ]))
    (packedWordAppend 5280
      (packedWordAppend 2640
        freelyPackedNat%[
            0x69b69269b4db4934da6d,
            0xa49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da,
            0x6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934,
            0xda6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db49,
            0x34da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db,
            0x4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4,
            0xdb4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269,
            0xb4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b692,
            0x69b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b6,
            0x9269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369,
            0xb69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d3
          ]
        freelyPackedNat%[
            0x69b69269b4db4934da6d,
            0xa49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da,
            0x6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934,
            0xda6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db49,
            0x34da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db,
            0x4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4,
            0xdb4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269,
            0xb4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b692,
            0x69b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b6,
            0x9269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369,
            0xb69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d3
          ])
      (packedWordAppend 2640
        freelyPackedNat%[
            0x69b69269b4db4934da6d,
            0xa49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da,
            0x6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934,
            0xda6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db49,
            0x34da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db,
            0x4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4,
            0xdb4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269,
            0xb4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b692,
            0x69b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b6,
            0x9269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369,
            0xb69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d3
          ]
        freelyPackedNat%[
            0x69b69269b4db4934da6d,
            0xa49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da,
            0x6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934,
            0xda6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db49,
            0x34da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db,
            0x4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4,
            0xdb4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269,
            0xb4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b692,
            0x69b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b6,
            0x9269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369,
            0xb69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d3
          ])))
private def splitPrime28Depth64D5D33AllMaskAtom2Small : ℕ :=
  0xd36d24d3
private theorem splitPrime28Depth64D5D33AllMaskAtom2Mod (n : ℕ) :
    splitPrime28Depth64D5D33AllMaskAtom2 (n % 33) =
      splitPrime28Depth64D5D33AllMaskAtom2 n :=
  by
  exact
    congrArg
      (fun x : ℤ ↦
        decide
          (x ∈ ([0, 1, 3, 4, 7, 9, 10, 12, 13, 15, 16, 19, 22, 25, 27, 28, 31] : List ℤ)))
      (splitPrimeScaledMod (dvd_refl 33) 19 n)
private theorem splitPrime28Depth64D5D33AllMaskAtom2Base :
    ∀ r : Fin 33,
      splitPrime28Depth64D5D33AllMaskAtom2Small.testBit r.val =
        splitPrime28Depth64D5D33AllMaskAtom2 r.val :=
  by decide +kernel
private theorem splitPrime28Depth64D5D33AllMaskAtom2Bit {j : ℕ} (hj : j < 21120) :
    splitPrime28Depth64D5D33AllMaskAtom2Word.testBit j =
      splitPrime28Depth64D5D33AllMaskAtom2 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime28Depth64D5D33AllMaskAtom2Word) (small :=
      splitPrime28Depth64D5D33AllMaskAtom2Small) (width := 33) (limit := 21120)
      (by decide) (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime28Depth64D5D33AllMaskAtom2Base ⟨j % 33, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime28Depth64D5D33AllMaskAtom2Mod j))

private def splitPrime28Depth64D5D33AllMaskAtom3 (n : ℕ) : Bool :=
  decide (n % 4 ≠ 0)
private def splitPrime28Depth64D5D33AllMaskAtom3Word : ℕ :=
  freelyPackedNat%[
      0xeeeeeeeeeeeeeeee,
      41 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
    ]
private def splitPrime28Depth64D5D33AllMaskAtom3Small : ℕ :=
  0xe
private theorem splitPrime28Depth64D5D33AllMaskAtom3Mod (n : ℕ) :
    splitPrime28Depth64D5D33AllMaskAtom3 (n % 4) =
      splitPrime28Depth64D5D33AllMaskAtom3 n :=
  by simp only [splitPrime28Depth64D5D33AllMaskAtom3, Nat.mod_mod]
private theorem splitPrime28Depth64D5D33AllMaskAtom3Base :
    ∀ r : Fin 4,
      splitPrime28Depth64D5D33AllMaskAtom3Small.testBit r.val =
        splitPrime28Depth64D5D33AllMaskAtom3 r.val :=
  by decide +kernel
private theorem splitPrime28Depth64D5D33AllMaskAtom3Bit {j : ℕ} (hj : j < 10560) :
    splitPrime28Depth64D5D33AllMaskAtom3Word.testBit j =
      splitPrime28Depth64D5D33AllMaskAtom3 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime28Depth64D5D33AllMaskAtom3Word) (small :=
      splitPrime28Depth64D5D33AllMaskAtom3Small) (width := 4) (limit := 10560) (by decide)
      (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime28Depth64D5D33AllMaskAtom3Base ⟨j % 4, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime28Depth64D5D33AllMaskAtom3Mod j))

theorem splitPrime28Depth64D5D33AllMaskValues (j : Fin 21120) :
    splitPrime28Depth64D5D33AllMaskDoubled.testBit j.val =
      splitPrime28Depth64D5D33AllMaskGood (j.val : ℤ) :=
  by
  rw [show
      splitPrime28Depth64D5D33AllMaskDoubled =
        splitPrime28Depth64D5D33AllMaskAtom0Word &&&
          (splitPrime28Depth64D5D33AllMaskAtom1Word |||
            splitPrime28Depth64D5D33AllMaskAtom2Word)
      by decide +kernel]
  simp only [Nat.testBit_and, Nat.testBit_or,
    splitPrime28Depth64D5D33AllMaskAtom0Bit j.isLt,
    splitPrime28Depth64D5D33AllMaskAtom1Bit j.isLt,
    splitPrime28Depth64D5D33AllMaskAtom2Bit j.isLt]
  change _ = splitPrime28Depth64D5D33.intGood (j.val : ℤ)
  rw [PeriodicTernaryRepresentation.intGood_nat]
  have h1 :
    (splitPrimePeriodicDepth oneOneTwoDepthThreePeriodic 19 5 320 (by decide) (by decide)
            (by decide) [0, 2, 3] candidate28OrdinaryD5_represents).good
        j.val =
      (splitPrime28Depth64D5D33AllMaskAtom0 j.val &&
        splitPrime28Depth64D5D33AllMaskAtom1 j.val) :=
    splitPrimePeriodicDepth_good oneOneTwoDepthThreePeriodic 19 5 320 (by decide)
      (by decide) (by decide) [0, 2, 3] candidate28OrdinaryD5_represents j.val
  have h2 :
    (splitPrimePeriodicDepth oneOneTwoDepthThreePeriodic 19 33 2112 (by decide)
            (by decide) (by decide)
            [0, 1, 3, 4, 7, 9, 10, 12, 13, 15, 16, 19, 22, 25, 27, 28, 31]
            candidate28OrdinaryD33_represents).good
        j.val =
      (splitPrime28Depth64D5D33AllMaskAtom0 j.val &&
        splitPrime28Depth64D5D33AllMaskAtom2 j.val) :=
    splitPrimePeriodicDepth_good oneOneTwoDepthThreePeriodic 19 33 2112 (by decide)
      (by decide) (by decide)
      [0, 1, 3, 4, 7, 9, 10, 12, 13, 15, 16, 19, 22, 25, 27, 28, 31]
      candidate28OrdinaryD33_represents j.val
  change
    _ =
      ((splitPrimePeriodicDepth oneOneTwoDepthThreePeriodic 19 5 320 (by decide)
              (by decide) (by decide) [0, 2, 3] candidate28OrdinaryD5_represents).good
          j.val ||
        (splitPrimePeriodicDepth oneOneTwoDepthThreePeriodic 19 33 2112 (by decide)
              (by decide) (by decide)
              [0, 1, 3, 4, 7, 9, 10, 12, 13, 15, 16, 19, 22, 25, 27, 28, 31]
              candidate28OrdinaryD33_represents).good
          j.val)
  rw [h1, h2]
  cases splitPrime28Depth64D5D33AllMaskAtom0 j.val <;> rfl

theorem splitPrime28Depth64D5D33AllMaskGuardValid (r : Fin 10560) :
    splitPrime28Depth64D5D33AllMaskRequired.testBit r.val =
      splitPrime28Depth64D5D33AllMaskGuard r.val :=
  by
  rw [show
      splitPrime28Depth64D5D33AllMaskRequired = splitPrime28Depth64D5D33AllMaskAtom3Word
      by decide +kernel]
  simp only [Nat.testBit_and, splitPrime28Depth64D5D33AllMaskAtom3Bit r.isLt,
    splitPrime28Depth64D5D33AllMaskAtom3, splitPrime28Depth64D5D33AllMaskGuard,
    Bool.decide_and, Bool.and_assoc]

end Freely290
