/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.PackedWordLiteral

public import LeanPool.Freely290.SplitPrime26Depth64D3D247AllMaskData
public import LeanPool.Freely290.SplitPrimeDepthWord

/-! # Split prime 26 depth 64 d3 d247 all mask

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

private def splitPrime26Depth64D3D247AllMaskAtom0 (n : ℕ) : Bool :=
  oneOneTwoDepthThreePeriodic.good (17 * n)
private def splitPrime26Depth64D3D247AllMaskAtom0Word : ℕ :=
  (packedWordAppend 47424
    (packedWordAppend 23712
      (packedWordAppend 11856
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0xbeffbffebfffbffebeffbffebfffbffebeffb,
                11 × 0xffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffb
              ]
            freelyPackedNat%[
                0xffebfffbffebeffbffebfffbffebeffbffebf,
                11 × 0xffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebf
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0xffbffebeffbffebfffbffebeffbffebfffbff,
                11 × 0xebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbff
              ]
            freelyPackedNat%[
                0xebeffbffebfffbffebeffbffebfffbffebeff,
                11 × 0xbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeff
              ]))
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0xbffebfffbffebeffbffebfffbffebeffbffeb,
                11 × 0xfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffeb
              ]
            freelyPackedNat%[
                0xfffbffebeffbffebfffbffebeffbffebfffbf,
                11 × 0xfebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbf
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0xfebeffbffebfffbffebeffbffebfffbffebef,
                11 × 0xfbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebef
              ]
            freelyPackedNat%[
                0xfbffebfffbffebeffbffebfffbffebeffbffe,
                11 × 0xbfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffe
              ])))
      (packedWordAppend 11856
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0xbfffbffebeffbffebfffbffebeffbffebfffb,
                11 × 0xffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffb
              ]
            freelyPackedNat%[
                0xffebeffbffebfffbffebeffbffebfffbffebe,
                11 × 0xffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebe
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0xffbffebfffbffebeffbffebfffbffebeffbff,
                11 × 0xebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbff
              ]
            freelyPackedNat%[
                0xebfffbffebeffbffebfffbffebeffbffebfff,
                11 × 0xbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfff
              ]))
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0xbffebeffbffebfffbffebeffbffebfffbffeb,
                11 × 0xeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffeb
              ]
            freelyPackedNat%[
                0xeffbffebfffbffebeffbffebfffbffebeffbf,
                11 × 0xfebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbf
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0xfebfffbffebeffbffebfffbffebeffbffebff,
                11 × 0xfbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebff
              ]
            freelyPackedNat%[
                0xfbffebeffbffebfffbffebeffbffebfffbffe,
                11 × 0xbeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffe
              ]))))
    (packedWordAppend 23712
      (packedWordAppend 11856
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0xbeffbffebfffbffebeffbffebfffbffebeffb,
                11 × 0xffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffb
              ]
            freelyPackedNat%[
                0xffebfffbffebeffbffebfffbffebeffbffebf,
                11 × 0xffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebf
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0xffbffebeffbffebfffbffebeffbffebfffbff,
                11 × 0xebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbff
              ]
            freelyPackedNat%[
                0xebeffbffebfffbffebeffbffebfffbffebeff,
                11 × 0xbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeff
              ]))
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0xbffebfffbffebeffbffebfffbffebeffbffeb,
                11 × 0xfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffeb
              ]
            freelyPackedNat%[
                0xfffbffebeffbffebfffbffebeffbffebfffbf,
                11 × 0xfebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbf
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0xfebeffbffebfffbffebeffbffebfffbffebef,
                11 × 0xfbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebef
              ]
            freelyPackedNat%[
                0xfbffebfffbffebeffbffebfffbffebeffbffe,
                11 × 0xbfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffe
              ])))
      (packedWordAppend 11856
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0xbfffbffebeffbffebfffbffebeffbffebfffb,
                11 × 0xffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffb
              ]
            freelyPackedNat%[
                0xffebeffbffebfffbffebeffbffebfffbffebe,
                11 × 0xffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebe
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0xffbffebfffbffebeffbffebfffbffebeffbff,
                11 × 0xebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbff
              ]
            freelyPackedNat%[
                0xebfffbffebeffbffebfffbffebeffbffebfff,
                11 × 0xbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfff
              ]))
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0xbffebeffbffebfffbffebeffbffebfffbffeb,
                11 × 0xeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffeb
              ]
            freelyPackedNat%[
                0xeffbffebfffbffebeffbffebfffbffebeffbf,
                11 × 0xfebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbf
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0xfebfffbffebeffbffebfffbffebeffbffebff,
                11 × 0xfbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebff
              ]
            freelyPackedNat%[
                0xfbffebeffbffebfffbffebeffbffebfffbffe,
                11 × 0xbeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffe
              ])))))
private def splitPrime26Depth64D3D247AllMaskAtom0Small : ℕ :=
  0xbeffbffebfffbffe
private theorem splitPrime26Depth64D3D247AllMaskAtom0Mod (n : ℕ) :
    splitPrime26Depth64D3D247AllMaskAtom0 (n % 64) =
      splitPrime26Depth64D3D247AllMaskAtom0 n :=
  by exact periodicGood_mul_mod oneOneTwoDepthThreePeriodic (by decide) 17 n
private theorem splitPrime26Depth64D3D247AllMaskAtom0Base :
    ∀ r : Fin 64,
      splitPrime26Depth64D3D247AllMaskAtom0Small.testBit r.val =
        splitPrime26Depth64D3D247AllMaskAtom0 r.val :=
  by decide +kernel
private theorem splitPrime26Depth64D3D247AllMaskAtom0Bit {j : ℕ} (hj : j < 94848) :
    splitPrime26Depth64D3D247AllMaskAtom0Word.testBit j =
      splitPrime26Depth64D3D247AllMaskAtom0 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime26Depth64D3D247AllMaskAtom0Word) (small :=
      splitPrime26Depth64D3D247AllMaskAtom0Small) (width := 64) (limit := 94848)
      (by decide) (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime26Depth64D3D247AllMaskAtom0Base
            ⟨j % 64, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime26Depth64D3D247AllMaskAtom0Mod j))

private def splitPrime26Depth64D3D247AllMaskAtom1 (n : ℕ) : Bool :=
  decide (((↑(17 * n) : ℤ) % 3) ∈ ([0, 1] : List ℤ))

/-- Chunk 0 of the table `splitPrime26Depth64D3D247AllMaskAtom1Word`. -/
private def splitPrime26Depth64D3D247AllMaskAtom1WordChunk0 : ℕ :=
  packedWordAppend 11856
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ]
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ]
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ]))
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ]
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ]
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ]))

/-- Chunk 1 of the table `splitPrime26Depth64D3D247AllMaskAtom1Word`. -/
private def splitPrime26Depth64D3D247AllMaskAtom1WordChunk1 : ℕ :=
  packedWordAppend 11856
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ]
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ]
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ]))
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ]
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ]
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ]))

/-- Chunk 2 of the table `splitPrime26Depth64D3D247AllMaskAtom1Word`. -/
private def splitPrime26Depth64D3D247AllMaskAtom1WordChunk2 : ℕ :=
  packedWordAppend 11856
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ]
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ]
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ]))
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ]
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ]
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ]))

/-- Chunk 3 of the table `splitPrime26Depth64D3D247AllMaskAtom1Word`. -/
private def splitPrime26Depth64D3D247AllMaskAtom1WordChunk3 : ℕ :=
  packedWordAppend 11856
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ]
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ]
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ]))
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ]
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ]
            freelyPackedNat%[
                0xb6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
                0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
                0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
                0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
              ]))

private def splitPrime26Depth64D3D247AllMaskAtom1Word : ℕ :=
  (packedWordAppend 47424
    (packedWordAppend 23712 splitPrime26Depth64D3D247AllMaskAtom1WordChunk0
      splitPrime26Depth64D3D247AllMaskAtom1WordChunk1)
    (packedWordAppend 23712 splitPrime26Depth64D3D247AllMaskAtom1WordChunk2
      splitPrime26Depth64D3D247AllMaskAtom1WordChunk3))
private def splitPrime26Depth64D3D247AllMaskAtom1Small : ℕ :=
  0x5
private theorem splitPrime26Depth64D3D247AllMaskAtom1Mod (n : ℕ) :
    splitPrime26Depth64D3D247AllMaskAtom1 (n % 3) =
      splitPrime26Depth64D3D247AllMaskAtom1 n :=
  by
  exact
    congrArg (fun x : ℤ ↦ decide (x ∈ ([0, 1] : List ℤ)))
      (splitPrimeScaledMod (dvd_refl 3) 17 n)
private theorem splitPrime26Depth64D3D247AllMaskAtom1Base :
    ∀ r : Fin 3,
      splitPrime26Depth64D3D247AllMaskAtom1Small.testBit r.val =
        splitPrime26Depth64D3D247AllMaskAtom1 r.val :=
  by decide +kernel
private theorem splitPrime26Depth64D3D247AllMaskAtom1Bit {j : ℕ} (hj : j < 94848) :
    splitPrime26Depth64D3D247AllMaskAtom1Word.testBit j =
      splitPrime26Depth64D3D247AllMaskAtom1 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime26Depth64D3D247AllMaskAtom1Word) (small :=
      splitPrime26Depth64D3D247AllMaskAtom1Small) (width := 3) (limit := 94848)
      (by decide) (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime26Depth64D3D247AllMaskAtom1Base ⟨j % 3, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime26Depth64D3D247AllMaskAtom1Mod j))

private def splitPrime26Depth64D3D247AllMaskAtom2 (n : ℕ) : Bool :=
  decide (((↑(17 * n) : ℤ) % 247) ∈ (candidate26OrdinaryD247Good : List ℤ))

/-- Chunk 0 of the table `splitPrime26Depth64D3D247AllMaskAtom2Word`. -/
private def splitPrime26Depth64D3D247AllMaskAtom2WordChunk0 : ℕ :=
  packedWordAppend 11856
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ]
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ]
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ]))
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ]
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ]
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ]))

/-- Chunk 1 of the table `splitPrime26Depth64D3D247AllMaskAtom2Word`. -/
private def splitPrime26Depth64D3D247AllMaskAtom2WordChunk1 : ℕ :=
  packedWordAppend 11856
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ]
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ]
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ]))
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ]
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ]
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ]))

/-- Chunk 2 of the table `splitPrime26Depth64D3D247AllMaskAtom2Word`. -/
private def splitPrime26Depth64D3D247AllMaskAtom2WordChunk2 : ℕ :=
  packedWordAppend 11856
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ]
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ]
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ]))
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ]
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ]
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ]))

/-- Chunk 3 of the table `splitPrime26Depth64D3D247AllMaskAtom2Word`. -/
private def splitPrime26Depth64D3D247AllMaskAtom2WordChunk3 : ℕ :=
  packedWordAppend 11856
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ]
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ]
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ]))
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ]
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ]
            freelyPackedNat%[
                0x41024803c884403027001480c00c005113089,
                0x24052040108816000222011c082049007910880604e002901801800a22611248,
                0x0a408021102c000444023810409200f221100c09c005203003001444c2249014,
                0x8100422058000888047020812401e442201813800a4060060028898449202902,
                0x008440b000111008e041024803c884403027001480c00c005113089240520401,
                0x08816000222011c082049007910880604e002901801800a226112480a4080211,
                0x02c000444023810409200f221100c09c005203003001444c2249014810042205,
                0x8000888047020812401e442201813800a4060060028898449202902008440b00,
                0x0111008e041024803c884403027001480c00c005113089240520401088160002,
                0x22011c082049007910880604e002901801800a226112480a408021102c000444,
                0x023810409200f221100c09c005203003001444c2249014810042205800088804,
                0x7020812401e442201813800a4060060028898449202902008440b000111008e0
              ]))

private def splitPrime26Depth64D3D247AllMaskAtom2Word : ℕ :=
  (packedWordAppend 47424
    (packedWordAppend 23712 splitPrime26Depth64D3D247AllMaskAtom2WordChunk0
      splitPrime26Depth64D3D247AllMaskAtom2WordChunk1)
    (packedWordAppend 23712 splitPrime26Depth64D3D247AllMaskAtom2WordChunk2
      splitPrime26Depth64D3D247AllMaskAtom2WordChunk3))
private def splitPrime26Depth64D3D247AllMaskAtom2Small : ℕ :=
  0x20812401e442201813800a4060060028898449202902008440b000111008e0
private theorem splitPrime26Depth64D3D247AllMaskAtom2Mod (n : ℕ) :
    splitPrime26Depth64D3D247AllMaskAtom2 (n % 247) =
      splitPrime26Depth64D3D247AllMaskAtom2 n :=
  by
  exact
    congrArg (fun x : ℤ ↦ decide (x ∈ (candidate26OrdinaryD247Good : List ℤ)))
      (splitPrimeScaledMod (dvd_refl 247) 17 n)
private theorem splitPrime26Depth64D3D247AllMaskAtom2Base :
    ∀ r : Fin 247,
      splitPrime26Depth64D3D247AllMaskAtom2Small.testBit r.val =
        splitPrime26Depth64D3D247AllMaskAtom2 r.val :=
  by decide +kernel
private theorem splitPrime26Depth64D3D247AllMaskAtom2Bit {j : ℕ} (hj : j < 94848) :
    splitPrime26Depth64D3D247AllMaskAtom2Word.testBit j =
      splitPrime26Depth64D3D247AllMaskAtom2 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime26Depth64D3D247AllMaskAtom2Word) (small :=
      splitPrime26Depth64D3D247AllMaskAtom2Small) (width := 247) (limit := 94848)
      (by decide) (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime26Depth64D3D247AllMaskAtom2Base
            ⟨j % 247, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime26Depth64D3D247AllMaskAtom2Mod j))

private def splitPrime26Depth64D3D247AllMaskAtom3 (n : ℕ) : Bool :=
  decide (n % 4 ≠ 0)
private def splitPrime26Depth64D3D247AllMaskAtom3Word : ℕ :=
  (packedWordAppend 23712
    (packedWordAppend 11856
      (packedWordAppend 5928
        (packedWordAppend 2964
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ]
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ])
        (packedWordAppend 2964
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ]
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ]))
      (packedWordAppend 5928
        (packedWordAppend 2964
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ]
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ])
        (packedWordAppend 2964
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ]
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ])))
    (packedWordAppend 11856
      (packedWordAppend 5928
        (packedWordAppend 2964
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ]
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ])
        (packedWordAppend 2964
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ]
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ]))
      (packedWordAppend 5928
        (packedWordAppend 2964
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ]
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ])
        (packedWordAppend 2964
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ]
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ]))))
private def splitPrime26Depth64D3D247AllMaskAtom3Small : ℕ :=
  0xe
private theorem splitPrime26Depth64D3D247AllMaskAtom3Mod (n : ℕ) :
    splitPrime26Depth64D3D247AllMaskAtom3 (n % 4) =
      splitPrime26Depth64D3D247AllMaskAtom3 n :=
  by simp only [splitPrime26Depth64D3D247AllMaskAtom3, Nat.mod_mod]
private theorem splitPrime26Depth64D3D247AllMaskAtom3Base :
    ∀ r : Fin 4,
      splitPrime26Depth64D3D247AllMaskAtom3Small.testBit r.val =
        splitPrime26Depth64D3D247AllMaskAtom3 r.val :=
  by decide +kernel
private theorem splitPrime26Depth64D3D247AllMaskAtom3Bit {j : ℕ} (hj : j < 47424) :
    splitPrime26Depth64D3D247AllMaskAtom3Word.testBit j =
      splitPrime26Depth64D3D247AllMaskAtom3 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime26Depth64D3D247AllMaskAtom3Word) (small :=
      splitPrime26Depth64D3D247AllMaskAtom3Small) (width := 4) (limit := 47424)
      (by decide) (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime26Depth64D3D247AllMaskAtom3Base ⟨j % 4, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime26Depth64D3D247AllMaskAtom3Mod j))

theorem splitPrime26Depth64D3D247AllMaskValues (j : Fin 94848) :
    splitPrime26Depth64D3D247AllMaskDoubled.testBit j.val =
      splitPrime26Depth64D3D247AllMaskGood (j.val : ℤ) :=
  by
  rw [show
      splitPrime26Depth64D3D247AllMaskDoubled =
        splitPrime26Depth64D3D247AllMaskAtom0Word &&&
          (splitPrime26Depth64D3D247AllMaskAtom1Word |||
            splitPrime26Depth64D3D247AllMaskAtom2Word)
      by decide +kernel]
  simp only [Nat.testBit_and, Nat.testBit_or,
    splitPrime26Depth64D3D247AllMaskAtom0Bit j.isLt,
    splitPrime26Depth64D3D247AllMaskAtom1Bit j.isLt,
    splitPrime26Depth64D3D247AllMaskAtom2Bit j.isLt]
  change _ = splitPrime26Depth64D3D247.intGood (j.val : ℤ)
  rw [PeriodicTernaryRepresentation.intGood_nat]
  have h1 :
    (splitPrimePeriodicDepth oneOneTwoDepthThreePeriodic 17 3 192 (by decide) (by decide)
            (by decide) [0, 1] candidate26OrdinaryD3_represents).good
        j.val =
      (splitPrime26Depth64D3D247AllMaskAtom0 j.val &&
        splitPrime26Depth64D3D247AllMaskAtom1 j.val) :=
    splitPrimePeriodicDepth_good oneOneTwoDepthThreePeriodic 17 3 192 (by decide)
      (by decide) (by decide) [0, 1] candidate26OrdinaryD3_represents j.val
  have h2 :
    (splitPrimePeriodicDepth oneOneTwoDepthThreePeriodic 17 247 15808 (by decide)
            (by decide) (by decide) candidate26OrdinaryD247Good
            candidate26OrdinaryD247Projective_represents).good
        j.val =
      (splitPrime26Depth64D3D247AllMaskAtom0 j.val &&
        splitPrime26Depth64D3D247AllMaskAtom2 j.val) :=
    splitPrimePeriodicDepth_good oneOneTwoDepthThreePeriodic 17 247 15808 (by decide)
      (by decide) (by decide) candidate26OrdinaryD247Good
      candidate26OrdinaryD247Projective_represents j.val
  change
    _ =
      ((splitPrimePeriodicDepth oneOneTwoDepthThreePeriodic 17 3 192 (by decide)
              (by decide) (by decide) [0, 1] candidate26OrdinaryD3_represents).good
          j.val ||
        (splitPrimePeriodicDepth oneOneTwoDepthThreePeriodic 17 247 15808 (by decide)
              (by decide) (by decide) candidate26OrdinaryD247Good
              candidate26OrdinaryD247Projective_represents).good
          j.val)
  rw [h1, h2]
  cases splitPrime26Depth64D3D247AllMaskAtom0 j.val <;> rfl

theorem splitPrime26Depth64D3D247AllMaskGuardValid (r : Fin 47424) :
    splitPrime26Depth64D3D247AllMaskRequired.testBit r.val =
      splitPrime26Depth64D3D247AllMaskGuard r.val :=
  by
  rw [show
      splitPrime26Depth64D3D247AllMaskRequired = splitPrime26Depth64D3D247AllMaskAtom3Word
      by decide +kernel]
  simp only [splitPrime26Depth64D3D247AllMaskAtom3Bit r.isLt,
    splitPrime26Depth64D3D247AllMaskAtom3, splitPrime26Depth64D3D247AllMaskGuard]

end Freely290
