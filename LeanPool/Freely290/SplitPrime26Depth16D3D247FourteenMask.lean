/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.PackedWordLiteral

public import LeanPool.Freely290.SplitPrime26Depth16D3D247FourteenMaskData
public import LeanPool.Freely290.SplitPrimeDepthWord

/-! # Split prime 26 depth 16 d3 d247 fourteen mask

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

private def splitPrime26Depth16D3D247FourteenMaskAtom0 (n : ℕ) : Bool :=
  splitPrimeOneOneTwoSixteen.good (17 * n)
private def splitPrime26Depth16D3D247FourteenMaskAtom0Word : ℕ :=
  (packedWordAppend 11856
    (packedWordAppend 5928
      (packedWordAppend 2964
        freelyPackedNat%[
            0xbefebefebefebefebefebefebefebefebefeb,
            11 × 0xefebefebefebefebefebefebefebefebefebefebefebefebefebefebefebefeb
          ]
        freelyPackedNat%[
            0xefebefebefebefebefebefebefebefebefebe,
            11 × 0xfebefebefebefebefebefebefebefebefebefebefebefebefebefebefebefebe
          ])
      (packedWordAppend 2964
        freelyPackedNat%[
            0xfebefebefebefebefebefebefebefebefebef,
            11 × 0xebefebefebefebefebefebefebefebefebefebefebefebefebefebefebefebef
          ]
        freelyPackedNat%[
            0xebefebefebefebefebefebefebefebefebefe,
            11 × 0xbefebefebefebefebefebefebefebefebefebefebefebefebefebefebefebefe
          ]))
    (packedWordAppend 5928
      (packedWordAppend 2964
        freelyPackedNat%[
            0xbefebefebefebefebefebefebefebefebefeb,
            11 × 0xefebefebefebefebefebefebefebefebefebefebefebefebefebefebefebefeb
          ]
        freelyPackedNat%[
            0xefebefebefebefebefebefebefebefebefebe,
            11 × 0xfebefebefebefebefebefebefebefebefebefebefebefebefebefebefebefebe
          ])
      (packedWordAppend 2964
        freelyPackedNat%[
            0xfebefebefebefebefebefebefebefebefebef,
            11 × 0xebefebefebefebefebefebefebefebefebefebefebefebefebefebefebefebef
          ]
        freelyPackedNat%[
            0xebefebefebefebefebefebefebefebefebefe,
            11 × 0xbefebefebefebefebefebefebefebefebefebefebefebefebefebefebefebefe
          ])))
private def splitPrime26Depth16D3D247FourteenMaskAtom0Small : ℕ :=
  0xbefe
private theorem splitPrime26Depth16D3D247FourteenMaskAtom0Mod (n : ℕ) :
    splitPrime26Depth16D3D247FourteenMaskAtom0 (n % 16) =
      splitPrime26Depth16D3D247FourteenMaskAtom0 n :=
  by exact periodicGood_mul_mod splitPrimeOneOneTwoSixteen (by decide) 17 n
private theorem splitPrime26Depth16D3D247FourteenMaskAtom0Base :
    ∀ r : Fin 16,
      splitPrime26Depth16D3D247FourteenMaskAtom0Small.testBit r.val =
        splitPrime26Depth16D3D247FourteenMaskAtom0 r.val :=
  by decide +kernel
private theorem splitPrime26Depth16D3D247FourteenMaskAtom0Bit {j : ℕ} (hj : j < 23712) :
    splitPrime26Depth16D3D247FourteenMaskAtom0Word.testBit j =
      splitPrime26Depth16D3D247FourteenMaskAtom0 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime26Depth16D3D247FourteenMaskAtom0Word) (small :=
      splitPrime26Depth16D3D247FourteenMaskAtom0Small) (width := 16) (limit := 23712)
      (by decide) (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime26Depth16D3D247FourteenMaskAtom0Base
            ⟨j % 16, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime26Depth16D3D247FourteenMaskAtom0Mod j))

private def splitPrime26Depth16D3D247FourteenMaskAtom1 (n : ℕ) : Bool :=
  decide (((↑(17 * n) : ℤ) % 3) ∈ ([0, 1] : List ℤ))
private def splitPrime26Depth16D3D247FourteenMaskAtom1Word : ℕ :=
  (packedWordAppend 11856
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
          ])))
private def splitPrime26Depth16D3D247FourteenMaskAtom1Small : ℕ :=
  0x5
private theorem splitPrime26Depth16D3D247FourteenMaskAtom1Mod (n : ℕ) :
    splitPrime26Depth16D3D247FourteenMaskAtom1 (n % 3) =
      splitPrime26Depth16D3D247FourteenMaskAtom1 n :=
  by
  exact
    congrArg (fun x : ℤ ↦ decide (x ∈ ([0, 1] : List ℤ)))
      (splitPrimeScaledMod (dvd_refl 3) 17 n)
private theorem splitPrime26Depth16D3D247FourteenMaskAtom1Base :
    ∀ r : Fin 3,
      splitPrime26Depth16D3D247FourteenMaskAtom1Small.testBit r.val =
        splitPrime26Depth16D3D247FourteenMaskAtom1 r.val :=
  by decide +kernel
private theorem splitPrime26Depth16D3D247FourteenMaskAtom1Bit {j : ℕ} (hj : j < 23712) :
    splitPrime26Depth16D3D247FourteenMaskAtom1Word.testBit j =
      splitPrime26Depth16D3D247FourteenMaskAtom1 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime26Depth16D3D247FourteenMaskAtom1Word) (small :=
      splitPrime26Depth16D3D247FourteenMaskAtom1Small) (width := 3) (limit := 23712)
      (by decide) (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime26Depth16D3D247FourteenMaskAtom1Base
            ⟨j % 3, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime26Depth16D3D247FourteenMaskAtom1Mod j))

private def splitPrime26Depth16D3D247FourteenMaskAtom2 (n : ℕ) : Bool :=
  decide (((↑(17 * n) : ℤ) % 247) ∈ (candidate26OrdinaryD247Good : List ℤ))
private def splitPrime26Depth16D3D247FourteenMaskAtom2Word : ℕ :=
  (packedWordAppend 11856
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
          ])))
private def splitPrime26Depth16D3D247FourteenMaskAtom2Small : ℕ :=
  0x20812401e442201813800a4060060028898449202902008440b000111008e0
private theorem splitPrime26Depth16D3D247FourteenMaskAtom2Mod (n : ℕ) :
    splitPrime26Depth16D3D247FourteenMaskAtom2 (n % 247) =
      splitPrime26Depth16D3D247FourteenMaskAtom2 n :=
  by
  exact
    congrArg (fun x : ℤ ↦ decide (x ∈ (candidate26OrdinaryD247Good : List ℤ)))
      (splitPrimeScaledMod (dvd_refl 247) 17 n)
private theorem splitPrime26Depth16D3D247FourteenMaskAtom2Base :
    ∀ r : Fin 247,
      splitPrime26Depth16D3D247FourteenMaskAtom2Small.testBit r.val =
        splitPrime26Depth16D3D247FourteenMaskAtom2 r.val :=
  by decide +kernel
private theorem splitPrime26Depth16D3D247FourteenMaskAtom2Bit {j : ℕ} (hj : j < 23712) :
    splitPrime26Depth16D3D247FourteenMaskAtom2Word.testBit j =
      splitPrime26Depth16D3D247FourteenMaskAtom2 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime26Depth16D3D247FourteenMaskAtom2Word) (small :=
      splitPrime26Depth16D3D247FourteenMaskAtom2Small) (width := 247) (limit := 23712)
      (by decide) (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime26Depth16D3D247FourteenMaskAtom2Base
            ⟨j % 247, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime26Depth16D3D247FourteenMaskAtom2Mod j))

private def splitPrime26Depth16D3D247FourteenMaskAtom3 (n : ℕ) : Bool :=
  decide (n % 16 = 14)
private def splitPrime26Depth16D3D247FourteenMaskAtom3Word : ℕ :=
  freelyPackedNat%[
      0x40004000400040004000,
      46 × 0x4000400040004000400040004000400040004000400040004000400040004000
    ]
private def splitPrime26Depth16D3D247FourteenMaskAtom3Small : ℕ :=
  0x4000
private theorem splitPrime26Depth16D3D247FourteenMaskAtom3Mod (n : ℕ) :
    splitPrime26Depth16D3D247FourteenMaskAtom3 (n % 16) =
      splitPrime26Depth16D3D247FourteenMaskAtom3 n :=
  by simp only [splitPrime26Depth16D3D247FourteenMaskAtom3, Nat.mod_mod]
private theorem splitPrime26Depth16D3D247FourteenMaskAtom3Base :
    ∀ r : Fin 16,
      splitPrime26Depth16D3D247FourteenMaskAtom3Small.testBit r.val =
        splitPrime26Depth16D3D247FourteenMaskAtom3 r.val :=
  by decide +kernel
private theorem splitPrime26Depth16D3D247FourteenMaskAtom3Bit {j : ℕ} (hj : j < 11856) :
    splitPrime26Depth16D3D247FourteenMaskAtom3Word.testBit j =
      splitPrime26Depth16D3D247FourteenMaskAtom3 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime26Depth16D3D247FourteenMaskAtom3Word) (small :=
      splitPrime26Depth16D3D247FourteenMaskAtom3Small) (width := 16) (limit := 11856)
      (by decide) (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime26Depth16D3D247FourteenMaskAtom3Base
            ⟨j % 16, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime26Depth16D3D247FourteenMaskAtom3Mod j))

private def splitPrime26Depth16D3D247FourteenMaskAtom4 (n : ℕ) : Bool :=
  decide (n % 4 ≠ 0)
private def splitPrime26Depth16D3D247FourteenMaskAtom4Word : ℕ :=
  freelyPackedNat%[
      0xeeeeeeeeeeeeeeeeeeee,
      46 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
    ]
private def splitPrime26Depth16D3D247FourteenMaskAtom4Small : ℕ :=
  0xe
private theorem splitPrime26Depth16D3D247FourteenMaskAtom4Mod (n : ℕ) :
    splitPrime26Depth16D3D247FourteenMaskAtom4 (n % 4) =
      splitPrime26Depth16D3D247FourteenMaskAtom4 n :=
  by simp only [splitPrime26Depth16D3D247FourteenMaskAtom4, Nat.mod_mod]
private theorem splitPrime26Depth16D3D247FourteenMaskAtom4Base :
    ∀ r : Fin 4,
      splitPrime26Depth16D3D247FourteenMaskAtom4Small.testBit r.val =
        splitPrime26Depth16D3D247FourteenMaskAtom4 r.val :=
  by decide +kernel
private theorem splitPrime26Depth16D3D247FourteenMaskAtom4Bit {j : ℕ} (hj : j < 11856) :
    splitPrime26Depth16D3D247FourteenMaskAtom4Word.testBit j =
      splitPrime26Depth16D3D247FourteenMaskAtom4 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime26Depth16D3D247FourteenMaskAtom4Word) (small :=
      splitPrime26Depth16D3D247FourteenMaskAtom4Small) (width := 4) (limit := 11856)
      (by decide) (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime26Depth16D3D247FourteenMaskAtom4Base
            ⟨j % 4, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime26Depth16D3D247FourteenMaskAtom4Mod j))

theorem splitPrime26Depth16D3D247FourteenMaskValues (j : Fin 23712) :
    splitPrime26Depth16D3D247FourteenMaskDoubled.testBit j.val =
      splitPrime26Depth16D3D247FourteenMaskGood (j.val : ℤ) :=
  by
  rw [show
      splitPrime26Depth16D3D247FourteenMaskDoubled =
        splitPrime26Depth16D3D247FourteenMaskAtom0Word &&&
          (splitPrime26Depth16D3D247FourteenMaskAtom1Word |||
            splitPrime26Depth16D3D247FourteenMaskAtom2Word)
      by decide +kernel]
  simp only [Nat.testBit_and, Nat.testBit_or,
    splitPrime26Depth16D3D247FourteenMaskAtom0Bit j.isLt,
    splitPrime26Depth16D3D247FourteenMaskAtom1Bit j.isLt,
    splitPrime26Depth16D3D247FourteenMaskAtom2Bit j.isLt]
  change _ = splitPrime26Depth16D3D247.intGood (j.val : ℤ)
  rw [PeriodicTernaryRepresentation.intGood_nat]
  have h1 :
    (splitPrimePeriodicDepth splitPrimeOneOneTwoSixteen 17 3 48 (by decide) (by decide)
            (by decide) [0, 1] candidate26OrdinaryD3_represents).good
        j.val =
      (splitPrime26Depth16D3D247FourteenMaskAtom0 j.val &&
        splitPrime26Depth16D3D247FourteenMaskAtom1 j.val) :=
    splitPrimePeriodicDepth_good splitPrimeOneOneTwoSixteen 17 3 48 (by decide)
      (by decide) (by decide) [0, 1] candidate26OrdinaryD3_represents j.val
  have h2 :
    (splitPrimePeriodicDepth splitPrimeOneOneTwoSixteen 17 247 3952 (by decide)
            (by decide) (by decide) candidate26OrdinaryD247Good
            candidate26OrdinaryD247Projective_represents).good
        j.val =
      (splitPrime26Depth16D3D247FourteenMaskAtom0 j.val &&
        splitPrime26Depth16D3D247FourteenMaskAtom2 j.val) :=
    splitPrimePeriodicDepth_good splitPrimeOneOneTwoSixteen 17 247 3952 (by decide)
      (by decide) (by decide) candidate26OrdinaryD247Good
      candidate26OrdinaryD247Projective_represents j.val
  change
    _ =
      ((splitPrimePeriodicDepth splitPrimeOneOneTwoSixteen 17 3 48 (by decide) (by decide)
              (by decide) [0, 1] candidate26OrdinaryD3_represents).good
          j.val ||
        (splitPrimePeriodicDepth splitPrimeOneOneTwoSixteen 17 247 3952 (by decide)
              (by decide) (by decide) candidate26OrdinaryD247Good
              candidate26OrdinaryD247Projective_represents).good
          j.val)
  rw [h1, h2]
  cases splitPrime26Depth16D3D247FourteenMaskAtom0 j.val <;> rfl

theorem splitPrime26Depth16D3D247FourteenMaskGuardValid (r : Fin 11856) :
    splitPrime26Depth16D3D247FourteenMaskRequired.testBit r.val =
      splitPrime26Depth16D3D247FourteenMaskGuard r.val :=
  by
  rw [show
      splitPrime26Depth16D3D247FourteenMaskRequired =
        splitPrime26Depth16D3D247FourteenMaskAtom3Word &&&
          splitPrime26Depth16D3D247FourteenMaskAtom4Word
      by decide +kernel]
  simp only [Nat.testBit_and, splitPrime26Depth16D3D247FourteenMaskAtom3Bit r.isLt,
    splitPrime26Depth16D3D247FourteenMaskAtom4Bit r.isLt,
    splitPrime26Depth16D3D247FourteenMaskAtom3,
    splitPrime26Depth16D3D247FourteenMaskAtom4,
    splitPrime26Depth16D3D247FourteenMaskGuard, Bool.decide_and]

end Freely290
