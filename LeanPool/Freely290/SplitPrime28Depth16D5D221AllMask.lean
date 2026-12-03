/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.PackedWordLiteral

public import LeanPool.Freely290.SplitPrime28Depth16D5D221AllMaskData
public import LeanPool.Freely290.SplitPrimeDepthWord

/-! # Split prime 28 depth 16 d5 d221 all mask

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

private def splitPrime28Depth16D5D221AllMaskAtom0 (n : ℕ) : Bool :=
  splitPrimeOneOneTwoSixteen.good (19 * n)
private def splitPrime28Depth16D5D221AllMaskAtom0Word : ℕ :=
  (packedWordAppend 17680
    (packedWordAppend 8840
      (packedWordAppend 4420
        (packedWordAppend 2208
          freelyPackedNat%[
              0xfafefafefafefafefafefafefafefafefafefafef,
              8 × 0xafefafefafefafefafefafefafefafefafefafefafefafefafefafefafefafef
            ]
          freelyPackedNat%[
              0xafefafefafefafefafefafefafefafefafefafef,
              8 × 0xafefafefafefafefafefafefafefafefafefafefafefafefafefafefafefafef
            ])
        (packedWordAppend 2208
          freelyPackedNat%[
              0xafefafefafefafefafefafefafefafefafefafefa,
              8 × 0xfefafefafefafefafefafefafefafefafefafefafefafefafefafefafefafefa
            ]
          freelyPackedNat%[
              0xfefafefafefafefafefafefafefafefafefafefa,
              8 × 0xfefafefafefafefafefafefafefafefafefafefafefafefafefafefafefafefa
            ]))
      (packedWordAppend 4420
        (packedWordAppend 2208
          freelyPackedNat%[
              0xfefafefafefafefafefafefafefafefafefafefaf,
              8 × 0xefafefafefafefafefafefafefafefafefafefafefafefafefafefafefafefaf
            ]
          freelyPackedNat%[
              0xefafefafefafefafefafefafefafefafefafefaf,
              8 × 0xefafefafefafefafefafefafefafefafefafefafefafefafefafefafefafefaf
            ])
        (packedWordAppend 2208
          freelyPackedNat%[
              0xefafefafefafefafefafefafefafefafefafefafe,
              8 × 0xfafefafefafefafefafefafefafefafefafefafefafefafefafefafefafefafe
            ]
          freelyPackedNat%[
              0xfafefafefafefafefafefafefafefafefafefafe,
              8 × 0xfafefafefafefafefafefafefafefafefafefafefafefafefafefafefafefafe
            ])))
    (packedWordAppend 8840
      (packedWordAppend 4420
        (packedWordAppend 2208
          freelyPackedNat%[
              0xfafefafefafefafefafefafefafefafefafefafef,
              8 × 0xafefafefafefafefafefafefafefafefafefafefafefafefafefafefafefafef
            ]
          freelyPackedNat%[
              0xafefafefafefafefafefafefafefafefafefafef,
              8 × 0xafefafefafefafefafefafefafefafefafefafefafefafefafefafefafefafef
            ])
        (packedWordAppend 2208
          freelyPackedNat%[
              0xafefafefafefafefafefafefafefafefafefafefa,
              8 × 0xfefafefafefafefafefafefafefafefafefafefafefafefafefafefafefafefa
            ]
          freelyPackedNat%[
              0xfefafefafefafefafefafefafefafefafefafefa,
              8 × 0xfefafefafefafefafefafefafefafefafefafefafefafefafefafefafefafefa
            ]))
      (packedWordAppend 4420
        (packedWordAppend 2208
          freelyPackedNat%[
              0xfefafefafefafefafefafefafefafefafefafefaf,
              8 × 0xefafefafefafefafefafefafefafefafefafefafefafefafefafefafefafefaf
            ]
          freelyPackedNat%[
              0xefafefafefafefafefafefafefafefafefafefaf,
              8 × 0xefafefafefafefafefafefafefafefafefafefafefafefafefafefafefafefaf
            ])
        (packedWordAppend 2208
          freelyPackedNat%[
              0xefafefafefafefafefafefafefafefafefafefafe,
              8 × 0xfafefafefafefafefafefafefafefafefafefafefafefafefafefafefafefafe
            ]
          freelyPackedNat%[
              0xfafefafefafefafefafefafefafefafefafefafe,
              8 × 0xfafefafefafefafefafefafefafefafefafefafefafefafefafefafefafefafe
            ]))))
private def splitPrime28Depth16D5D221AllMaskAtom0Small : ℕ :=
  0xfafe
private theorem splitPrime28Depth16D5D221AllMaskAtom0Mod (n : ℕ) :
    splitPrime28Depth16D5D221AllMaskAtom0 (n % 16) =
      splitPrime28Depth16D5D221AllMaskAtom0 n :=
  by exact periodicGood_mul_mod splitPrimeOneOneTwoSixteen (by decide) 19 n
private theorem splitPrime28Depth16D5D221AllMaskAtom0Base :
    ∀ r : Fin 16,
      splitPrime28Depth16D5D221AllMaskAtom0Small.testBit r.val =
        splitPrime28Depth16D5D221AllMaskAtom0 r.val :=
  by decide +kernel
private theorem splitPrime28Depth16D5D221AllMaskAtom0Bit {j : ℕ} (hj : j < 35360) :
    splitPrime28Depth16D5D221AllMaskAtom0Word.testBit j =
      splitPrime28Depth16D5D221AllMaskAtom0 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime28Depth16D5D221AllMaskAtom0Word) (small :=
      splitPrime28Depth16D5D221AllMaskAtom0Small) (width := 16) (limit := 35360)
      (by decide) (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime28Depth16D5D221AllMaskAtom0Base
            ⟨j % 16, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime28Depth16D5D221AllMaskAtom0Mod j))

private def splitPrime28Depth16D5D221AllMaskAtom1 (n : ℕ) : Bool :=
  decide (((↑(19 * n) : ℤ) % 5) ∈ ([0, 2, 3] : List ℤ))
private def splitPrime28Depth16D5D221AllMaskAtom1Word : ℕ :=
  (packedWordAppend 17680
    (packedWordAppend 8840
      (packedWordAppend 4420
        (packedWordAppend 2208
          freelyPackedNat%[
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
              0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
              0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
              0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5
            ]
          freelyPackedNat%[
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
              0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
              0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
              0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad
            ])
        (packedWordAppend 2208
          freelyPackedNat%[
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
              0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
              0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
              0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5
            ]
          freelyPackedNat%[
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
              0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
              0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
              0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad
            ]))
      (packedWordAppend 4420
        (packedWordAppend 2208
          freelyPackedNat%[
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
              0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
              0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
              0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5
            ]
          freelyPackedNat%[
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
              0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
              0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
              0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad
            ])
        (packedWordAppend 2208
          freelyPackedNat%[
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
              0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
              0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
              0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5
            ]
          freelyPackedNat%[
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
              0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
              0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
              0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad
            ])))
    (packedWordAppend 8840
      (packedWordAppend 4420
        (packedWordAppend 2208
          freelyPackedNat%[
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
              0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
              0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
              0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5
            ]
          freelyPackedNat%[
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
              0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
              0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
              0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad
            ])
        (packedWordAppend 2208
          freelyPackedNat%[
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
              0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
              0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
              0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5
            ]
          freelyPackedNat%[
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
              0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
              0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
              0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad
            ]))
      (packedWordAppend 4420
        (packedWordAppend 2208
          freelyPackedNat%[
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
              0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
              0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
              0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5
            ]
          freelyPackedNat%[
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
              0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
              0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
              0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad
            ])
        (packedWordAppend 2208
          freelyPackedNat%[
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
              0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
              0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
              0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5
            ]
          freelyPackedNat%[
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
              0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,
              0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
              0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,
              0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,
              0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,
              0xb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad
            ]))))
private def splitPrime28Depth16D5D221AllMaskAtom1Small : ℕ :=
  0xd
private theorem splitPrime28Depth16D5D221AllMaskAtom1Mod (n : ℕ) :
    splitPrime28Depth16D5D221AllMaskAtom1 (n % 5) =
      splitPrime28Depth16D5D221AllMaskAtom1 n :=
  by
  exact
    congrArg (fun x : ℤ ↦ decide (x ∈ ([0, 2, 3] : List ℤ)))
      (splitPrimeScaledMod (dvd_refl 5) 19 n)
private theorem splitPrime28Depth16D5D221AllMaskAtom1Base :
    ∀ r : Fin 5,
      splitPrime28Depth16D5D221AllMaskAtom1Small.testBit r.val =
        splitPrime28Depth16D5D221AllMaskAtom1 r.val :=
  by decide +kernel
private theorem splitPrime28Depth16D5D221AllMaskAtom1Bit {j : ℕ} (hj : j < 35360) :
    splitPrime28Depth16D5D221AllMaskAtom1Word.testBit j =
      splitPrime28Depth16D5D221AllMaskAtom1 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime28Depth16D5D221AllMaskAtom1Word) (small :=
      splitPrime28Depth16D5D221AllMaskAtom1Small) (width := 5) (limit := 35360)
      (by decide) (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime28Depth16D5D221AllMaskAtom1Base ⟨j % 5, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime28Depth16D5D221AllMaskAtom1Mod j))

private def splitPrime28Depth16D5D221AllMaskAtom2 (n : ℕ) : Bool :=
  decide (((↑(19 * n) : ℤ) % 221) ∈ (candidate28OrdinaryD221Good : List ℤ))
private def splitPrime28Depth16D5D221AllMaskAtom2Word : ℕ :=
  (packedWordAppend 17680
    (packedWordAppend 8840
      (packedWordAppend 4420
        (packedWordAppend 2208
          freelyPackedNat%[
              0x9081008434608a01480882041a000582041101280,
              0x51062c21008109484080421a304500a40441020d0002c1020880940288316108,
              0x04084a42040210d18228052022081068001608104404a014418b084020425210,
              0x2010868c114029011040834000b04082202500a20c5842010212908100843460,
              0x8a01480882041a00058204110128051062c21008109484080421a304500a4044,
              0x1020d0002c102088094028831610804084a42040210d18228052022081068001,
              0x608104404a014418b0840204252102010868c114029011040834000b04082202,
              0x500a20c58420102129081008434608a01480882041a00058204110128051062c,
              0x21008109484080421a304500a40441020d0002c102088094028831610804084a
            ]
          freelyPackedNat%[
              0x42040210d18228052022081068001608104404a0,
              0x14418b0840204252102010868c114029011040834000b04082202500a20c5842,
              0x0102129081008434608a01480882041a00058204110128051062c21008109484,
              0x080421a304500a40441020d0002c102088094028831610804084a42040210d18,
              0x228052022081068001608104404a014418b0840204252102010868c114029011,
              0x040834000b04082202500a20c58420102129081008434608a01480882041a000,
              0x58204110128051062c21008109484080421a304500a40441020d0002c1020880,
              0x94028831610804084a42040210d18228052022081068001608104404a014418b,
              0x0840204252102010868c114029011040834000b04082202500a20c5842010212
            ])
        (packedWordAppend 2208
          freelyPackedNat%[
              0x9081008434608a01480882041a000582041101280,
              0x51062c21008109484080421a304500a40441020d0002c1020880940288316108,
              0x04084a42040210d18228052022081068001608104404a014418b084020425210,
              0x2010868c114029011040834000b04082202500a20c5842010212908100843460,
              0x8a01480882041a00058204110128051062c21008109484080421a304500a4044,
              0x1020d0002c102088094028831610804084a42040210d18228052022081068001,
              0x608104404a014418b0840204252102010868c114029011040834000b04082202,
              0x500a20c58420102129081008434608a01480882041a00058204110128051062c,
              0x21008109484080421a304500a40441020d0002c102088094028831610804084a
            ]
          freelyPackedNat%[
              0x42040210d18228052022081068001608104404a0,
              0x14418b0840204252102010868c114029011040834000b04082202500a20c5842,
              0x0102129081008434608a01480882041a00058204110128051062c21008109484,
              0x080421a304500a40441020d0002c102088094028831610804084a42040210d18,
              0x228052022081068001608104404a014418b0840204252102010868c114029011,
              0x040834000b04082202500a20c58420102129081008434608a01480882041a000,
              0x58204110128051062c21008109484080421a304500a40441020d0002c1020880,
              0x94028831610804084a42040210d18228052022081068001608104404a014418b,
              0x0840204252102010868c114029011040834000b04082202500a20c5842010212
            ]))
      (packedWordAppend 4420
        (packedWordAppend 2208
          freelyPackedNat%[
              0x9081008434608a01480882041a000582041101280,
              0x51062c21008109484080421a304500a40441020d0002c1020880940288316108,
              0x04084a42040210d18228052022081068001608104404a014418b084020425210,
              0x2010868c114029011040834000b04082202500a20c5842010212908100843460,
              0x8a01480882041a00058204110128051062c21008109484080421a304500a4044,
              0x1020d0002c102088094028831610804084a42040210d18228052022081068001,
              0x608104404a014418b0840204252102010868c114029011040834000b04082202,
              0x500a20c58420102129081008434608a01480882041a00058204110128051062c,
              0x21008109484080421a304500a40441020d0002c102088094028831610804084a
            ]
          freelyPackedNat%[
              0x42040210d18228052022081068001608104404a0,
              0x14418b0840204252102010868c114029011040834000b04082202500a20c5842,
              0x0102129081008434608a01480882041a00058204110128051062c21008109484,
              0x080421a304500a40441020d0002c102088094028831610804084a42040210d18,
              0x228052022081068001608104404a014418b0840204252102010868c114029011,
              0x040834000b04082202500a20c58420102129081008434608a01480882041a000,
              0x58204110128051062c21008109484080421a304500a40441020d0002c1020880,
              0x94028831610804084a42040210d18228052022081068001608104404a014418b,
              0x0840204252102010868c114029011040834000b04082202500a20c5842010212
            ])
        (packedWordAppend 2208
          freelyPackedNat%[
              0x9081008434608a01480882041a000582041101280,
              0x51062c21008109484080421a304500a40441020d0002c1020880940288316108,
              0x04084a42040210d18228052022081068001608104404a014418b084020425210,
              0x2010868c114029011040834000b04082202500a20c5842010212908100843460,
              0x8a01480882041a00058204110128051062c21008109484080421a304500a4044,
              0x1020d0002c102088094028831610804084a42040210d18228052022081068001,
              0x608104404a014418b0840204252102010868c114029011040834000b04082202,
              0x500a20c58420102129081008434608a01480882041a00058204110128051062c,
              0x21008109484080421a304500a40441020d0002c102088094028831610804084a
            ]
          freelyPackedNat%[
              0x42040210d18228052022081068001608104404a0,
              0x14418b0840204252102010868c114029011040834000b04082202500a20c5842,
              0x0102129081008434608a01480882041a00058204110128051062c21008109484,
              0x080421a304500a40441020d0002c102088094028831610804084a42040210d18,
              0x228052022081068001608104404a014418b0840204252102010868c114029011,
              0x040834000b04082202500a20c58420102129081008434608a01480882041a000,
              0x58204110128051062c21008109484080421a304500a40441020d0002c1020880,
              0x94028831610804084a42040210d18228052022081068001608104404a014418b,
              0x0840204252102010868c114029011040834000b04082202500a20c5842010212
            ])))
    (packedWordAppend 8840
      (packedWordAppend 4420
        (packedWordAppend 2208
          freelyPackedNat%[
              0x9081008434608a01480882041a000582041101280,
              0x51062c21008109484080421a304500a40441020d0002c1020880940288316108,
              0x04084a42040210d18228052022081068001608104404a014418b084020425210,
              0x2010868c114029011040834000b04082202500a20c5842010212908100843460,
              0x8a01480882041a00058204110128051062c21008109484080421a304500a4044,
              0x1020d0002c102088094028831610804084a42040210d18228052022081068001,
              0x608104404a014418b0840204252102010868c114029011040834000b04082202,
              0x500a20c58420102129081008434608a01480882041a00058204110128051062c,
              0x21008109484080421a304500a40441020d0002c102088094028831610804084a
            ]
          freelyPackedNat%[
              0x42040210d18228052022081068001608104404a0,
              0x14418b0840204252102010868c114029011040834000b04082202500a20c5842,
              0x0102129081008434608a01480882041a00058204110128051062c21008109484,
              0x080421a304500a40441020d0002c102088094028831610804084a42040210d18,
              0x228052022081068001608104404a014418b0840204252102010868c114029011,
              0x040834000b04082202500a20c58420102129081008434608a01480882041a000,
              0x58204110128051062c21008109484080421a304500a40441020d0002c1020880,
              0x94028831610804084a42040210d18228052022081068001608104404a014418b,
              0x0840204252102010868c114029011040834000b04082202500a20c5842010212
            ])
        (packedWordAppend 2208
          freelyPackedNat%[
              0x9081008434608a01480882041a000582041101280,
              0x51062c21008109484080421a304500a40441020d0002c1020880940288316108,
              0x04084a42040210d18228052022081068001608104404a014418b084020425210,
              0x2010868c114029011040834000b04082202500a20c5842010212908100843460,
              0x8a01480882041a00058204110128051062c21008109484080421a304500a4044,
              0x1020d0002c102088094028831610804084a42040210d18228052022081068001,
              0x608104404a014418b0840204252102010868c114029011040834000b04082202,
              0x500a20c58420102129081008434608a01480882041a00058204110128051062c,
              0x21008109484080421a304500a40441020d0002c102088094028831610804084a
            ]
          freelyPackedNat%[
              0x42040210d18228052022081068001608104404a0,
              0x14418b0840204252102010868c114029011040834000b04082202500a20c5842,
              0x0102129081008434608a01480882041a00058204110128051062c21008109484,
              0x080421a304500a40441020d0002c102088094028831610804084a42040210d18,
              0x228052022081068001608104404a014418b0840204252102010868c114029011,
              0x040834000b04082202500a20c58420102129081008434608a01480882041a000,
              0x58204110128051062c21008109484080421a304500a40441020d0002c1020880,
              0x94028831610804084a42040210d18228052022081068001608104404a014418b,
              0x0840204252102010868c114029011040834000b04082202500a20c5842010212
            ]))
      (packedWordAppend 4420
        (packedWordAppend 2208
          freelyPackedNat%[
              0x9081008434608a01480882041a000582041101280,
              0x51062c21008109484080421a304500a40441020d0002c1020880940288316108,
              0x04084a42040210d18228052022081068001608104404a014418b084020425210,
              0x2010868c114029011040834000b04082202500a20c5842010212908100843460,
              0x8a01480882041a00058204110128051062c21008109484080421a304500a4044,
              0x1020d0002c102088094028831610804084a42040210d18228052022081068001,
              0x608104404a014418b0840204252102010868c114029011040834000b04082202,
              0x500a20c58420102129081008434608a01480882041a00058204110128051062c,
              0x21008109484080421a304500a40441020d0002c102088094028831610804084a
            ]
          freelyPackedNat%[
              0x42040210d18228052022081068001608104404a0,
              0x14418b0840204252102010868c114029011040834000b04082202500a20c5842,
              0x0102129081008434608a01480882041a00058204110128051062c21008109484,
              0x080421a304500a40441020d0002c102088094028831610804084a42040210d18,
              0x228052022081068001608104404a014418b0840204252102010868c114029011,
              0x040834000b04082202500a20c58420102129081008434608a01480882041a000,
              0x58204110128051062c21008109484080421a304500a40441020d0002c1020880,
              0x94028831610804084a42040210d18228052022081068001608104404a014418b,
              0x0840204252102010868c114029011040834000b04082202500a20c5842010212
            ])
        (packedWordAppend 2208
          freelyPackedNat%[
              0x9081008434608a01480882041a000582041101280,
              0x51062c21008109484080421a304500a40441020d0002c1020880940288316108,
              0x04084a42040210d18228052022081068001608104404a014418b084020425210,
              0x2010868c114029011040834000b04082202500a20c5842010212908100843460,
              0x8a01480882041a00058204110128051062c21008109484080421a304500a4044,
              0x1020d0002c102088094028831610804084a42040210d18228052022081068001,
              0x608104404a014418b0840204252102010868c114029011040834000b04082202,
              0x500a20c58420102129081008434608a01480882041a00058204110128051062c,
              0x21008109484080421a304500a40441020d0002c102088094028831610804084a
            ]
          freelyPackedNat%[
              0x42040210d18228052022081068001608104404a0,
              0x14418b0840204252102010868c114029011040834000b04082202500a20c5842,
              0x0102129081008434608a01480882041a00058204110128051062c21008109484,
              0x080421a304500a40441020d0002c102088094028831610804084a42040210d18,
              0x228052022081068001608104404a014418b0840204252102010868c114029011,
              0x040834000b04082202500a20c58420102129081008434608a01480882041a000,
              0x58204110128051062c21008109484080421a304500a40441020d0002c1020880,
              0x94028831610804084a42040210d18228052022081068001608104404a014418b,
              0x0840204252102010868c114029011040834000b04082202500a20c5842010212
            ]))))
private def splitPrime28Depth16D5D221AllMaskAtom2Small : ℕ :=
  0x12102010868c114029011040834000b04082202500a20c5842010212
private theorem splitPrime28Depth16D5D221AllMaskAtom2Mod (n : ℕ) :
    splitPrime28Depth16D5D221AllMaskAtom2 (n % 221) =
      splitPrime28Depth16D5D221AllMaskAtom2 n :=
  by
  exact
    congrArg (fun x : ℤ ↦ decide (x ∈ (candidate28OrdinaryD221Good : List ℤ)))
      (splitPrimeScaledMod (dvd_refl 221) 19 n)
private theorem splitPrime28Depth16D5D221AllMaskAtom2Base :
    ∀ r : Fin 221,
      splitPrime28Depth16D5D221AllMaskAtom2Small.testBit r.val =
        splitPrime28Depth16D5D221AllMaskAtom2 r.val :=
  by decide +kernel
private theorem splitPrime28Depth16D5D221AllMaskAtom2Bit {j : ℕ} (hj : j < 35360) :
    splitPrime28Depth16D5D221AllMaskAtom2Word.testBit j =
      splitPrime28Depth16D5D221AllMaskAtom2 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime28Depth16D5D221AllMaskAtom2Word) (small :=
      splitPrime28Depth16D5D221AllMaskAtom2Small) (width := 221) (limit := 35360)
      (by decide) (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime28Depth16D5D221AllMaskAtom2Base
            ⟨j % 221, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime28Depth16D5D221AllMaskAtom2Mod j))

private def splitPrime28Depth16D5D221AllMaskAtom3 (n : ℕ) : Bool :=
  decide (n % 4 ≠ 0)
private def splitPrime28Depth16D5D221AllMaskAtom3Word : ℕ :=
  (packedWordAppend 8840
    (packedWordAppend 4420
      (packedWordAppend 2208
        freelyPackedNat%[
            0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
            8 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
          ]
        freelyPackedNat%[
            0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
            8 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
          ])
      (packedWordAppend 2208
        freelyPackedNat%[
            0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
            8 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
          ]
        freelyPackedNat%[
            0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
            8 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
          ]))
    (packedWordAppend 4420
      (packedWordAppend 2208
        freelyPackedNat%[
            0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
            8 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
          ]
        freelyPackedNat%[
            0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
            8 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
          ])
      (packedWordAppend 2208
        freelyPackedNat%[
            0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
            8 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
          ]
        freelyPackedNat%[
            0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
            8 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
          ])))
private def splitPrime28Depth16D5D221AllMaskAtom3Small : ℕ :=
  0xe
private theorem splitPrime28Depth16D5D221AllMaskAtom3Mod (n : ℕ) :
    splitPrime28Depth16D5D221AllMaskAtom3 (n % 4) =
      splitPrime28Depth16D5D221AllMaskAtom3 n :=
  by simp only [splitPrime28Depth16D5D221AllMaskAtom3, Nat.mod_mod]
private theorem splitPrime28Depth16D5D221AllMaskAtom3Base :
    ∀ r : Fin 4,
      splitPrime28Depth16D5D221AllMaskAtom3Small.testBit r.val =
        splitPrime28Depth16D5D221AllMaskAtom3 r.val :=
  by decide +kernel
private theorem splitPrime28Depth16D5D221AllMaskAtom3Bit {j : ℕ} (hj : j < 17680) :
    splitPrime28Depth16D5D221AllMaskAtom3Word.testBit j =
      splitPrime28Depth16D5D221AllMaskAtom3 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime28Depth16D5D221AllMaskAtom3Word) (small :=
      splitPrime28Depth16D5D221AllMaskAtom3Small) (width := 4) (limit := 17680)
      (by decide) (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime28Depth16D5D221AllMaskAtom3Base ⟨j % 4, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime28Depth16D5D221AllMaskAtom3Mod j))

theorem splitPrime28Depth16D5D221AllMaskValues (j : Fin 35360) :
    splitPrime28Depth16D5D221AllMaskDoubled.testBit j.val =
      splitPrime28Depth16D5D221AllMaskGood (j.val : ℤ) :=
  by
  rw [show
      splitPrime28Depth16D5D221AllMaskDoubled =
        splitPrime28Depth16D5D221AllMaskAtom0Word &&&
          (splitPrime28Depth16D5D221AllMaskAtom1Word |||
            splitPrime28Depth16D5D221AllMaskAtom2Word)
      by decide +kernel]
  simp only [Nat.testBit_and, Nat.testBit_or,
    splitPrime28Depth16D5D221AllMaskAtom0Bit j.isLt,
    splitPrime28Depth16D5D221AllMaskAtom1Bit j.isLt,
    splitPrime28Depth16D5D221AllMaskAtom2Bit j.isLt]
  change _ = splitPrime28Depth16D5D221.intGood (j.val : ℤ)
  rw [PeriodicTernaryRepresentation.intGood_nat]
  have h1 :
    (splitPrimePeriodicDepth splitPrimeOneOneTwoSixteen 19 5 80 (by decide) (by decide)
            (by decide) [0, 2, 3] candidate28OrdinaryD5_represents).good
        j.val =
      (splitPrime28Depth16D5D221AllMaskAtom0 j.val &&
        splitPrime28Depth16D5D221AllMaskAtom1 j.val) :=
    splitPrimePeriodicDepth_good splitPrimeOneOneTwoSixteen 19 5 80 (by decide)
      (by decide) (by decide) [0, 2, 3] candidate28OrdinaryD5_represents j.val
  have h2 :
    (splitPrimePeriodicDepth splitPrimeOneOneTwoSixteen 19 221 3536 (by decide)
            (by decide) (by decide) candidate28OrdinaryD221Good
            candidate28OrdinaryD221Projective_represents).good
        j.val =
      (splitPrime28Depth16D5D221AllMaskAtom0 j.val &&
        splitPrime28Depth16D5D221AllMaskAtom2 j.val) :=
    splitPrimePeriodicDepth_good splitPrimeOneOneTwoSixteen 19 221 3536 (by decide)
      (by decide) (by decide) candidate28OrdinaryD221Good
      candidate28OrdinaryD221Projective_represents j.val
  change
    _ =
      ((splitPrimePeriodicDepth splitPrimeOneOneTwoSixteen 19 5 80 (by decide) (by decide)
              (by decide) [0, 2, 3] candidate28OrdinaryD5_represents).good
          j.val ||
        (splitPrimePeriodicDepth splitPrimeOneOneTwoSixteen 19 221 3536 (by decide)
              (by decide) (by decide) candidate28OrdinaryD221Good
              candidate28OrdinaryD221Projective_represents).good
          j.val)
  rw [h1, h2]
  cases splitPrime28Depth16D5D221AllMaskAtom0 j.val <;> rfl

theorem splitPrime28Depth16D5D221AllMaskGuardValid (r : Fin 17680) :
    splitPrime28Depth16D5D221AllMaskRequired.testBit r.val =
      splitPrime28Depth16D5D221AllMaskGuard r.val :=
  by
  rw [show
      splitPrime28Depth16D5D221AllMaskRequired = splitPrime28Depth16D5D221AllMaskAtom3Word
      by decide +kernel]
  simp only [Nat.testBit_and, splitPrime28Depth16D5D221AllMaskAtom3Bit r.isLt,
    splitPrime28Depth16D5D221AllMaskAtom3, splitPrime28Depth16D5D221AllMaskGuard,
    Bool.decide_and, Bool.and_assoc]

end Freely290
