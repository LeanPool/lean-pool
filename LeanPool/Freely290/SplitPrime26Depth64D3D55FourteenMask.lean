/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.PackedWordLiteral

public import LeanPool.Freely290.SplitPrime26Depth64D3D55FourteenMaskData
public import LeanPool.Freely290.SplitPrimeDepthWord

/-! # Split prime 26 depth 64 d3 d55 fourteen mask

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

private def splitPrime26Depth64D3D55FourteenMaskAtom0 (n : ℕ) : Bool :=
  oneOneTwoDepthThreePeriodic.good (17 * n)
private def splitPrime26Depth64D3D55FourteenMaskAtom0Word : ℕ :=
  (packedWordAppend 10560
    (packedWordAppend 5280
      (packedWordAppend 2640
        freelyPackedNat%[
            0xbeffbffebfffbffebeff,
            10 × 0xbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeff
          ]
        freelyPackedNat%[
            0xbffebfffbffebeffbffe,
            10 × 0xbfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffe
          ])
      (packedWordAppend 2640
        freelyPackedNat%[
            0xbfffbffebeffbffebfff,
            10 × 0xbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfff
          ]
        freelyPackedNat%[
            0xbffebeffbffebfffbffe,
            10 × 0xbeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffe
          ]))
    (packedWordAppend 5280
      (packedWordAppend 2640
        freelyPackedNat%[
            0xbeffbffebfffbffebeff,
            10 × 0xbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeff
          ]
        freelyPackedNat%[
            0xbffebfffbffebeffbffe,
            10 × 0xbfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffe
          ])
      (packedWordAppend 2640
        freelyPackedNat%[
            0xbfffbffebeffbffebfff,
            10 × 0xbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfff
          ]
        freelyPackedNat%[
            0xbffebeffbffebfffbffe,
            10 × 0xbeffbffebfffbffebeffbffebfffbffebeffbffebfffbffebeffbffebfffbffe
          ])))
private def splitPrime26Depth64D3D55FourteenMaskAtom0Small : ℕ :=
  0xbeffbffebfffbffe
private theorem splitPrime26Depth64D3D55FourteenMaskAtom0Mod (n : ℕ) :
    splitPrime26Depth64D3D55FourteenMaskAtom0 (n % 64) =
      splitPrime26Depth64D3D55FourteenMaskAtom0 n :=
  by exact periodicGood_mul_mod oneOneTwoDepthThreePeriodic (by decide) 17 n
private theorem splitPrime26Depth64D3D55FourteenMaskAtom0Base :
    ∀ r : Fin 64,
      splitPrime26Depth64D3D55FourteenMaskAtom0Small.testBit r.val =
        splitPrime26Depth64D3D55FourteenMaskAtom0 r.val :=
  by decide +kernel
private theorem splitPrime26Depth64D3D55FourteenMaskAtom0Bit {j : ℕ} (hj : j < 21120) :
    splitPrime26Depth64D3D55FourteenMaskAtom0Word.testBit j =
      splitPrime26Depth64D3D55FourteenMaskAtom0 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime26Depth64D3D55FourteenMaskAtom0Word) (small :=
      splitPrime26Depth64D3D55FourteenMaskAtom0Small) (width := 64) (limit := 21120)
      (by decide) (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime26Depth64D3D55FourteenMaskAtom0Base
            ⟨j % 64, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime26Depth64D3D55FourteenMaskAtom0Mod j))

private def splitPrime26Depth64D3D55FourteenMaskAtom1 (n : ℕ) : Bool :=
  decide (((↑(17 * n) : ℤ) % 3) ∈ ([0, 1] : List ℤ))
private def splitPrime26Depth64D3D55FourteenMaskAtom1Word : ℕ :=
  (packedWordAppend 10560
    (packedWordAppend 5280
      (packedWordAppend 2640
        freelyPackedNat%[
            0xb6db6db6db6db6db6db6,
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
            0xb6db6db6db6db6db6db6,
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
      (packedWordAppend 2640
        freelyPackedNat%[
            0xb6db6db6db6db6db6db6,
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
            0xb6db6db6db6db6db6db6,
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
    (packedWordAppend 5280
      (packedWordAppend 2640
        freelyPackedNat%[
            0xb6db6db6db6db6db6db6,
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
            0xb6db6db6db6db6db6db6,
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
      (packedWordAppend 2640
        freelyPackedNat%[
            0xb6db6db6db6db6db6db6,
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
            0xb6db6db6db6db6db6db6,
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
          ])))
private def splitPrime26Depth64D3D55FourteenMaskAtom1Small : ℕ :=
  0x5
private theorem splitPrime26Depth64D3D55FourteenMaskAtom1Mod (n : ℕ) :
    splitPrime26Depth64D3D55FourteenMaskAtom1 (n % 3) =
      splitPrime26Depth64D3D55FourteenMaskAtom1 n :=
  by
  exact
    congrArg (fun x : ℤ ↦ decide (x ∈ ([0, 1] : List ℤ)))
      (splitPrimeScaledMod (dvd_refl 3) 17 n)
private theorem splitPrime26Depth64D3D55FourteenMaskAtom1Base :
    ∀ r : Fin 3,
      splitPrime26Depth64D3D55FourteenMaskAtom1Small.testBit r.val =
        splitPrime26Depth64D3D55FourteenMaskAtom1 r.val :=
  by decide +kernel
private theorem splitPrime26Depth64D3D55FourteenMaskAtom1Bit {j : ℕ} (hj : j < 21120) :
    splitPrime26Depth64D3D55FourteenMaskAtom1Word.testBit j =
      splitPrime26Depth64D3D55FourteenMaskAtom1 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime26Depth64D3D55FourteenMaskAtom1Word) (small :=
      splitPrime26Depth64D3D55FourteenMaskAtom1Small) (width := 3) (limit := 21120)
      (by decide) (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime26Depth64D3D55FourteenMaskAtom1Base
            ⟨j % 3, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime26Depth64D3D55FourteenMaskAtom1Mod j))

private def splitPrime26Depth64D3D55FourteenMaskAtom2 (n : ℕ) : Bool :=
  decide
    (((↑(17 * n) : ℤ) % 55) ∈ ([3, 12, 22, 23, 27, 33, 37, 38, 42, 47, 48, 53] : List ℤ))
private def splitPrime26Depth64D3D55FourteenMaskAtom2Word : ℕ :=
  (packedWordAppend 10560
    (packedWordAppend 5280
      (packedWordAppend 2640
        freelyPackedNat%[
            0x90a50042501081214a00,
            0x84a0210242940109404204852802128084090a50042501081214a0084a021024,
            0x2940109404204852802128084090a50042501081214a0084a021024294010940,
            0x4204852802128084090a50042501081214a0084a021024294010940420485280,
            0x2128084090a50042501081214a0084a021024294010940420485280212808409,
            0x0a50042501081214a0084a0210242940109404204852802128084090a5004250,
            0x1081214a0084a0210242940109404204852802128084090a50042501081214a0,
            0x084a0210242940109404204852802128084090a50042501081214a0084a02102,
            0x42940109404204852802128084090a50042501081214a0084a02102429401094,
            0x04204852802128084090a50042501081214a0084a02102429401094042048528,
            0x02128084090a50042501081214a0084a02102429401094042048528021280840
          ]
        freelyPackedNat%[
            0x90a50042501081214a00,
            0x84a0210242940109404204852802128084090a50042501081214a0084a021024,
            0x2940109404204852802128084090a50042501081214a0084a021024294010940,
            0x4204852802128084090a50042501081214a0084a021024294010940420485280,
            0x2128084090a50042501081214a0084a021024294010940420485280212808409,
            0x0a50042501081214a0084a0210242940109404204852802128084090a5004250,
            0x1081214a0084a0210242940109404204852802128084090a50042501081214a0,
            0x084a0210242940109404204852802128084090a50042501081214a0084a02102,
            0x42940109404204852802128084090a50042501081214a0084a02102429401094,
            0x04204852802128084090a50042501081214a0084a02102429401094042048528,
            0x02128084090a50042501081214a0084a02102429401094042048528021280840
          ])
      (packedWordAppend 2640
        freelyPackedNat%[
            0x90a50042501081214a00,
            0x84a0210242940109404204852802128084090a50042501081214a0084a021024,
            0x2940109404204852802128084090a50042501081214a0084a021024294010940,
            0x4204852802128084090a50042501081214a0084a021024294010940420485280,
            0x2128084090a50042501081214a0084a021024294010940420485280212808409,
            0x0a50042501081214a0084a0210242940109404204852802128084090a5004250,
            0x1081214a0084a0210242940109404204852802128084090a50042501081214a0,
            0x084a0210242940109404204852802128084090a50042501081214a0084a02102,
            0x42940109404204852802128084090a50042501081214a0084a02102429401094,
            0x04204852802128084090a50042501081214a0084a02102429401094042048528,
            0x02128084090a50042501081214a0084a02102429401094042048528021280840
          ]
        freelyPackedNat%[
            0x90a50042501081214a00,
            0x84a0210242940109404204852802128084090a50042501081214a0084a021024,
            0x2940109404204852802128084090a50042501081214a0084a021024294010940,
            0x4204852802128084090a50042501081214a0084a021024294010940420485280,
            0x2128084090a50042501081214a0084a021024294010940420485280212808409,
            0x0a50042501081214a0084a0210242940109404204852802128084090a5004250,
            0x1081214a0084a0210242940109404204852802128084090a50042501081214a0,
            0x084a0210242940109404204852802128084090a50042501081214a0084a02102,
            0x42940109404204852802128084090a50042501081214a0084a02102429401094,
            0x04204852802128084090a50042501081214a0084a02102429401094042048528,
            0x02128084090a50042501081214a0084a02102429401094042048528021280840
          ]))
    (packedWordAppend 5280
      (packedWordAppend 2640
        freelyPackedNat%[
            0x90a50042501081214a00,
            0x84a0210242940109404204852802128084090a50042501081214a0084a021024,
            0x2940109404204852802128084090a50042501081214a0084a021024294010940,
            0x4204852802128084090a50042501081214a0084a021024294010940420485280,
            0x2128084090a50042501081214a0084a021024294010940420485280212808409,
            0x0a50042501081214a0084a0210242940109404204852802128084090a5004250,
            0x1081214a0084a0210242940109404204852802128084090a50042501081214a0,
            0x084a0210242940109404204852802128084090a50042501081214a0084a02102,
            0x42940109404204852802128084090a50042501081214a0084a02102429401094,
            0x04204852802128084090a50042501081214a0084a02102429401094042048528,
            0x02128084090a50042501081214a0084a02102429401094042048528021280840
          ]
        freelyPackedNat%[
            0x90a50042501081214a00,
            0x84a0210242940109404204852802128084090a50042501081214a0084a021024,
            0x2940109404204852802128084090a50042501081214a0084a021024294010940,
            0x4204852802128084090a50042501081214a0084a021024294010940420485280,
            0x2128084090a50042501081214a0084a021024294010940420485280212808409,
            0x0a50042501081214a0084a0210242940109404204852802128084090a5004250,
            0x1081214a0084a0210242940109404204852802128084090a50042501081214a0,
            0x084a0210242940109404204852802128084090a50042501081214a0084a02102,
            0x42940109404204852802128084090a50042501081214a0084a02102429401094,
            0x04204852802128084090a50042501081214a0084a02102429401094042048528,
            0x02128084090a50042501081214a0084a02102429401094042048528021280840
          ])
      (packedWordAppend 2640
        freelyPackedNat%[
            0x90a50042501081214a00,
            0x84a0210242940109404204852802128084090a50042501081214a0084a021024,
            0x2940109404204852802128084090a50042501081214a0084a021024294010940,
            0x4204852802128084090a50042501081214a0084a021024294010940420485280,
            0x2128084090a50042501081214a0084a021024294010940420485280212808409,
            0x0a50042501081214a0084a0210242940109404204852802128084090a5004250,
            0x1081214a0084a0210242940109404204852802128084090a50042501081214a0,
            0x084a0210242940109404204852802128084090a50042501081214a0084a02102,
            0x42940109404204852802128084090a50042501081214a0084a02102429401094,
            0x04204852802128084090a50042501081214a0084a02102429401094042048528,
            0x02128084090a50042501081214a0084a02102429401094042048528021280840
          ]
        freelyPackedNat%[
            0x90a50042501081214a00,
            0x84a0210242940109404204852802128084090a50042501081214a0084a021024,
            0x2940109404204852802128084090a50042501081214a0084a021024294010940,
            0x4204852802128084090a50042501081214a0084a021024294010940420485280,
            0x2128084090a50042501081214a0084a021024294010940420485280212808409,
            0x0a50042501081214a0084a0210242940109404204852802128084090a5004250,
            0x1081214a0084a0210242940109404204852802128084090a50042501081214a0,
            0x084a0210242940109404204852802128084090a50042501081214a0084a02102,
            0x42940109404204852802128084090a50042501081214a0084a02102429401094,
            0x04204852802128084090a50042501081214a0084a02102429401094042048528,
            0x02128084090a50042501081214a0084a02102429401094042048528021280840
          ])))
private def splitPrime26Depth64D3D55FourteenMaskAtom2Small : ℕ :=
  0x48528021280840
private theorem splitPrime26Depth64D3D55FourteenMaskAtom2Mod (n : ℕ) :
    splitPrime26Depth64D3D55FourteenMaskAtom2 (n % 55) =
      splitPrime26Depth64D3D55FourteenMaskAtom2 n :=
  by
  exact
    congrArg
      (fun x : ℤ ↦
        decide (x ∈ ([3, 12, 22, 23, 27, 33, 37, 38, 42, 47, 48, 53] : List ℤ)))
      (splitPrimeScaledMod (dvd_refl 55) 17 n)
private theorem splitPrime26Depth64D3D55FourteenMaskAtom2Base :
    ∀ r : Fin 55,
      splitPrime26Depth64D3D55FourteenMaskAtom2Small.testBit r.val =
        splitPrime26Depth64D3D55FourteenMaskAtom2 r.val :=
  by decide +kernel
private theorem splitPrime26Depth64D3D55FourteenMaskAtom2Bit {j : ℕ} (hj : j < 21120) :
    splitPrime26Depth64D3D55FourteenMaskAtom2Word.testBit j =
      splitPrime26Depth64D3D55FourteenMaskAtom2 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime26Depth64D3D55FourteenMaskAtom2Word) (small :=
      splitPrime26Depth64D3D55FourteenMaskAtom2Small) (width := 55) (limit := 21120)
      (by decide) (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime26Depth64D3D55FourteenMaskAtom2Base
            ⟨j % 55, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime26Depth64D3D55FourteenMaskAtom2Mod j))

private def splitPrime26Depth64D3D55FourteenMaskAtom3 (n : ℕ) : Bool :=
  decide (n % 16 = 14)
private def splitPrime26Depth64D3D55FourteenMaskAtom3Word : ℕ :=
  freelyPackedNat%[
      0x4000400040004000,
      41 × 0x4000400040004000400040004000400040004000400040004000400040004000
    ]
private def splitPrime26Depth64D3D55FourteenMaskAtom3Small : ℕ :=
  0x4000
private theorem splitPrime26Depth64D3D55FourteenMaskAtom3Mod (n : ℕ) :
    splitPrime26Depth64D3D55FourteenMaskAtom3 (n % 16) =
      splitPrime26Depth64D3D55FourteenMaskAtom3 n :=
  by simp only [splitPrime26Depth64D3D55FourteenMaskAtom3, Nat.mod_mod]
private theorem splitPrime26Depth64D3D55FourteenMaskAtom3Base :
    ∀ r : Fin 16,
      splitPrime26Depth64D3D55FourteenMaskAtom3Small.testBit r.val =
        splitPrime26Depth64D3D55FourteenMaskAtom3 r.val :=
  by decide +kernel
private theorem splitPrime26Depth64D3D55FourteenMaskAtom3Bit {j : ℕ} (hj : j < 10560) :
    splitPrime26Depth64D3D55FourteenMaskAtom3Word.testBit j =
      splitPrime26Depth64D3D55FourteenMaskAtom3 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime26Depth64D3D55FourteenMaskAtom3Word) (small :=
      splitPrime26Depth64D3D55FourteenMaskAtom3Small) (width := 16) (limit := 10560)
      (by decide) (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime26Depth64D3D55FourteenMaskAtom3Base
            ⟨j % 16, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime26Depth64D3D55FourteenMaskAtom3Mod j))

private def splitPrime26Depth64D3D55FourteenMaskAtom4 (n : ℕ) : Bool :=
  decide (n % 4 ≠ 0)
private def splitPrime26Depth64D3D55FourteenMaskAtom4Word : ℕ :=
  freelyPackedNat%[
      0xeeeeeeeeeeeeeeee,
      41 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
    ]
private def splitPrime26Depth64D3D55FourteenMaskAtom4Small : ℕ :=
  0xe
private theorem splitPrime26Depth64D3D55FourteenMaskAtom4Mod (n : ℕ) :
    splitPrime26Depth64D3D55FourteenMaskAtom4 (n % 4) =
      splitPrime26Depth64D3D55FourteenMaskAtom4 n :=
  by simp only [splitPrime26Depth64D3D55FourteenMaskAtom4, Nat.mod_mod]
private theorem splitPrime26Depth64D3D55FourteenMaskAtom4Base :
    ∀ r : Fin 4,
      splitPrime26Depth64D3D55FourteenMaskAtom4Small.testBit r.val =
        splitPrime26Depth64D3D55FourteenMaskAtom4 r.val :=
  by decide +kernel
private theorem splitPrime26Depth64D3D55FourteenMaskAtom4Bit {j : ℕ} (hj : j < 10560) :
    splitPrime26Depth64D3D55FourteenMaskAtom4Word.testBit j =
      splitPrime26Depth64D3D55FourteenMaskAtom4 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime26Depth64D3D55FourteenMaskAtom4Word) (small :=
      splitPrime26Depth64D3D55FourteenMaskAtom4Small) (width := 4) (limit := 10560)
      (by decide) (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime26Depth64D3D55FourteenMaskAtom4Base
            ⟨j % 4, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime26Depth64D3D55FourteenMaskAtom4Mod j))

theorem splitPrime26Depth64D3D55FourteenMaskValues (j : Fin 21120) :
    splitPrime26Depth64D3D55FourteenMaskDoubled.testBit j.val =
      splitPrime26Depth64D3D55FourteenMaskGood (j.val : ℤ) :=
  by
  rw [show
      splitPrime26Depth64D3D55FourteenMaskDoubled =
        splitPrime26Depth64D3D55FourteenMaskAtom0Word &&&
          (splitPrime26Depth64D3D55FourteenMaskAtom1Word |||
            splitPrime26Depth64D3D55FourteenMaskAtom2Word)
      by decide +kernel]
  simp only [Nat.testBit_and, Nat.testBit_or,
    splitPrime26Depth64D3D55FourteenMaskAtom0Bit j.isLt,
    splitPrime26Depth64D3D55FourteenMaskAtom1Bit j.isLt,
    splitPrime26Depth64D3D55FourteenMaskAtom2Bit j.isLt]
  change _ = splitPrime26Depth64D3D55.intGood (j.val : ℤ)
  rw [PeriodicTernaryRepresentation.intGood_nat]
  have h1 :
    (splitPrimePeriodicDepth oneOneTwoDepthThreePeriodic 17 3 192 (by decide) (by decide)
            (by decide) [0, 1] candidate26OrdinaryD3_represents).good
        j.val =
      (splitPrime26Depth64D3D55FourteenMaskAtom0 j.val &&
        splitPrime26Depth64D3D55FourteenMaskAtom1 j.val) :=
    splitPrimePeriodicDepth_good oneOneTwoDepthThreePeriodic 17 3 192 (by decide)
      (by decide) (by decide) [0, 1] candidate26OrdinaryD3_represents j.val
  have h2 :
    (splitPrimePeriodicDepth oneOneTwoDepthThreePeriodic 17 55 3520 (by decide)
            (by decide) (by decide) [3, 12, 22, 23, 27, 33, 37, 38, 42, 47, 48, 53]
            candidate26OrdinaryD55_represents).good
        j.val =
      (splitPrime26Depth64D3D55FourteenMaskAtom0 j.val &&
        splitPrime26Depth64D3D55FourteenMaskAtom2 j.val) :=
    splitPrimePeriodicDepth_good oneOneTwoDepthThreePeriodic 17 55 3520 (by decide)
      (by decide) (by decide) [3, 12, 22, 23, 27, 33, 37, 38, 42, 47, 48, 53]
      candidate26OrdinaryD55_represents j.val
  change
    _ =
      ((splitPrimePeriodicDepth oneOneTwoDepthThreePeriodic 17 3 192 (by decide)
              (by decide) (by decide) [0, 1] candidate26OrdinaryD3_represents).good
          j.val ||
        (splitPrimePeriodicDepth oneOneTwoDepthThreePeriodic 17 55 3520 (by decide)
              (by decide) (by decide) [3, 12, 22, 23, 27, 33, 37, 38, 42, 47, 48, 53]
              candidate26OrdinaryD55_represents).good
          j.val)
  rw [h1, h2]
  cases splitPrime26Depth64D3D55FourteenMaskAtom0 j.val <;> rfl

theorem splitPrime26Depth64D3D55FourteenMaskGuardValid (r : Fin 10560) :
    splitPrime26Depth64D3D55FourteenMaskRequired.testBit r.val =
      splitPrime26Depth64D3D55FourteenMaskGuard r.val :=
  by
  rw [show
      splitPrime26Depth64D3D55FourteenMaskRequired =
        splitPrime26Depth64D3D55FourteenMaskAtom3Word &&&
          splitPrime26Depth64D3D55FourteenMaskAtom4Word
      by decide +kernel]
  simp only [Nat.testBit_and, splitPrime26Depth64D3D55FourteenMaskAtom3Bit r.isLt,
    splitPrime26Depth64D3D55FourteenMaskAtom4Bit r.isLt,
    splitPrime26Depth64D3D55FourteenMaskAtom3, splitPrime26Depth64D3D55FourteenMaskAtom4,
    splitPrime26Depth64D3D55FourteenMaskGuard, Bool.decide_and]

end Freely290
