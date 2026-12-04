/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.SplitPrime28Depth64D9D33AllMaskData
public import LeanPool.Freely290.SplitPrimeDepthWord

/-! # Split prime 28 depth 64 d9 d33 all mask

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

private def splitPrime28Depth64D9D33AllMaskAtom0 (n : ℕ) : Bool :=
  oneOneTwoDepthThreePeriodic.good (19 * n)
private def splitPrime28Depth64D9D33AllMaskAtom0Word : ℕ :=
  freelyPackedNat%[
      0xfbfffafefbfffbfefbfffafefbfffbfe,
      49 × 0xfbfffafefbfffbfefbfffafefbfffbfefbfffafefbfffbfefbfffafefbfffbfe
    ]
private def splitPrime28Depth64D9D33AllMaskAtom0Small : ℕ :=
  0xfbfffafefbfffbfe
private theorem splitPrime28Depth64D9D33AllMaskAtom0Mod (n : ℕ) :
    splitPrime28Depth64D9D33AllMaskAtom0 (n % 64) =
      splitPrime28Depth64D9D33AllMaskAtom0 n :=
  by exact periodicGood_mul_mod oneOneTwoDepthThreePeriodic (by decide) 19 n
private theorem splitPrime28Depth64D9D33AllMaskAtom0Base :
    ∀ r : Fin 64,
      splitPrime28Depth64D9D33AllMaskAtom0Small.testBit r.val =
        splitPrime28Depth64D9D33AllMaskAtom0 r.val :=
  by decide +kernel
private theorem splitPrime28Depth64D9D33AllMaskAtom0Bit {j : ℕ} (hj : j < 12672) :
    splitPrime28Depth64D9D33AllMaskAtom0Word.testBit j =
      splitPrime28Depth64D9D33AllMaskAtom0 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime28Depth64D9D33AllMaskAtom0Word) (small :=
      splitPrime28Depth64D9D33AllMaskAtom0Small) (width := 64) (limit := 12672)
      (by decide) (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime28Depth64D9D33AllMaskAtom0Base ⟨j % 64, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime28Depth64D9D33AllMaskAtom0Mod j))

private def splitPrime28Depth64D9D33AllMaskAtom1 (n : ℕ) : Bool :=
  decide (((↑(19 * n) : ℤ) % 9) ∈ ([0, 1, 4, 7] : List ℤ))
private def splitPrime28Depth64D9D33AllMaskAtom1Word : ℕ :=
  freelyPackedNat%[
      0x49a4d269349a4d269349a4d269349a4d,
      0x269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d2,
      0x69349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,
      0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269,
      0x349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d2693,
      0x49a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26934,
      0x9a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349,
      0xa4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a,
      0x4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4,
      0xd269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d,
      0x269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d2,
      0x69349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,
      0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269,
      0x349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d2693,
      0x49a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26934,
      0x9a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349,
      0xa4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a,
      0x4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4,
      0xd269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d,
      0x269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d2,
      0x69349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,
      0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269,
      0x349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d2693,
      0x49a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26934,
      0x9a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349,
      0xa4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a,
      0x4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4,
      0xd269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d,
      0x269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d2,
      0x69349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,
      0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269,
      0x349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d2693,
      0x49a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26934,
      0x9a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349,
      0xa4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a,
      0x4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4,
      0xd269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d,
      0x269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d2,
      0x69349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,
      0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269,
      0x349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d2693,
      0x49a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26934,
      0x9a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349,
      0xa4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a,
      0x4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4,
      0xd269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d,
      0x269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d2,
      0x69349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d26,
      0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269,
      0x349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d2693
    ]
private def splitPrime28Depth64D9D33AllMaskAtom1Small : ℕ :=
  0x93
private theorem splitPrime28Depth64D9D33AllMaskAtom1Mod (n : ℕ) :
    splitPrime28Depth64D9D33AllMaskAtom1 (n % 9) =
      splitPrime28Depth64D9D33AllMaskAtom1 n :=
  by
  exact
    congrArg (fun x : ℤ ↦ decide (x ∈ ([0, 1, 4, 7] : List ℤ)))
      (splitPrimeScaledMod (dvd_refl 9) 19 n)
private theorem splitPrime28Depth64D9D33AllMaskAtom1Base :
    ∀ r : Fin 9,
      splitPrime28Depth64D9D33AllMaskAtom1Small.testBit r.val =
        splitPrime28Depth64D9D33AllMaskAtom1 r.val :=
  by decide +kernel
private theorem splitPrime28Depth64D9D33AllMaskAtom1Bit {j : ℕ} (hj : j < 12672) :
    splitPrime28Depth64D9D33AllMaskAtom1Word.testBit j =
      splitPrime28Depth64D9D33AllMaskAtom1 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime28Depth64D9D33AllMaskAtom1Word) (small :=
      splitPrime28Depth64D9D33AllMaskAtom1Small) (width := 9) (limit := 12672) (by decide)
      (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime28Depth64D9D33AllMaskAtom1Base ⟨j % 9, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime28Depth64D9D33AllMaskAtom1Mod j))

private def splitPrime28Depth64D9D33AllMaskAtom2 (n : ℕ) : Bool :=
  decide
    (((↑(19 * n) : ℤ) % 33) ∈
      ([0, 1, 3, 4, 7, 9, 10, 12, 13, 15, 16, 19, 22, 25, 27, 28, 31] : List ℤ))
private def splitPrime28Depth64D9D33AllMaskAtom2Word : ℕ :=
  freelyPackedNat%[
      0x69b69269b4db4934da6da49a6d36d24d,
      0x369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d2,
      0x4d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36,
      0xd24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d,
      0x36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a,
      0x6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da4,
      0x9a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da6d,
      0xa49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da,
      0x6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934,
      0xda6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db49,
      0x34da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db,
      0x4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4,
      0xdb4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269,
      0xb4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b692,
      0x69b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b6,
      0x9269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369,
      0xb69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d3,
      0x69b69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24,
      0xd369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d,
      0x24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d3,
      0x6d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6,
      0xd36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49,
      0xa6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da,
      0x49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da6,
      0xda49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934d,
      0xa6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db493,
      0x4da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4,
      0x934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4d,
      0xb4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b,
      0x4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b6926,
      0x9b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69,
      0x269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d369b,
      0x69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d36,
      0x9b69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d24d,
      0x369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36d2,
      0x4d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d36,
      0xd24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a6d,
      0x36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da49a,
      0x6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da6da4,
      0x9a6d36d24d369b69269b4db4934da6da49a6d36d24d369b69269b4db4934da6d,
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
private def splitPrime28Depth64D9D33AllMaskAtom2Small : ℕ :=
  0xd36d24d3
private theorem splitPrime28Depth64D9D33AllMaskAtom2Mod (n : ℕ) :
    splitPrime28Depth64D9D33AllMaskAtom2 (n % 33) =
      splitPrime28Depth64D9D33AllMaskAtom2 n :=
  by
  exact
    congrArg
      (fun x : ℤ ↦
        decide
          (x ∈ ([0, 1, 3, 4, 7, 9, 10, 12, 13, 15, 16, 19, 22, 25, 27, 28, 31] : List ℤ)))
      (splitPrimeScaledMod (dvd_refl 33) 19 n)
private theorem splitPrime28Depth64D9D33AllMaskAtom2Base :
    ∀ r : Fin 33,
      splitPrime28Depth64D9D33AllMaskAtom2Small.testBit r.val =
        splitPrime28Depth64D9D33AllMaskAtom2 r.val :=
  by decide +kernel
private theorem splitPrime28Depth64D9D33AllMaskAtom2Bit {j : ℕ} (hj : j < 12672) :
    splitPrime28Depth64D9D33AllMaskAtom2Word.testBit j =
      splitPrime28Depth64D9D33AllMaskAtom2 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime28Depth64D9D33AllMaskAtom2Word) (small :=
      splitPrime28Depth64D9D33AllMaskAtom2Small) (width := 33) (limit := 12672)
      (by decide) (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime28Depth64D9D33AllMaskAtom2Base ⟨j % 33, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime28Depth64D9D33AllMaskAtom2Mod j))

private def splitPrime28Depth64D9D33AllMaskAtom3 (n : ℕ) : Bool :=
  decide (n % 4 ≠ 0)
private def splitPrime28Depth64D9D33AllMaskAtom3Word : ℕ :=
  freelyPackedNat%[
      0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
      24 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
    ]
private def splitPrime28Depth64D9D33AllMaskAtom3Small : ℕ :=
  0xe
private theorem splitPrime28Depth64D9D33AllMaskAtom3Mod (n : ℕ) :
    splitPrime28Depth64D9D33AllMaskAtom3 (n % 4) =
      splitPrime28Depth64D9D33AllMaskAtom3 n :=
  by simp only [splitPrime28Depth64D9D33AllMaskAtom3, Nat.mod_mod]
private theorem splitPrime28Depth64D9D33AllMaskAtom3Base :
    ∀ r : Fin 4,
      splitPrime28Depth64D9D33AllMaskAtom3Small.testBit r.val =
        splitPrime28Depth64D9D33AllMaskAtom3 r.val :=
  by decide +kernel
private theorem splitPrime28Depth64D9D33AllMaskAtom3Bit {j : ℕ} (hj : j < 6336) :
    splitPrime28Depth64D9D33AllMaskAtom3Word.testBit j =
      splitPrime28Depth64D9D33AllMaskAtom3 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime28Depth64D9D33AllMaskAtom3Word) (small :=
      splitPrime28Depth64D9D33AllMaskAtom3Small) (width := 4) (limit := 6336) (by decide)
      (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime28Depth64D9D33AllMaskAtom3Base ⟨j % 4, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime28Depth64D9D33AllMaskAtom3Mod j))

private def splitPrime28Depth64D9D33AllMaskAtom4 (n : ℕ) : Bool :=
  decide (n % 9 ≠ 0)
private def splitPrime28Depth64D9D33AllMaskAtom4Word : ℕ :=
  freelyPackedNat%[
      0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7,
      0xfbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7f,
      0xbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fb,
      0xfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbf,
      0xdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfd,
      0xfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdf,
      0xeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe,
      0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfef,
      0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff,
      0x7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7,
      0xfbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7f,
      0xbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fb,
      0xfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbf,
      0xdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfd,
      0xfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdf,
      0xeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe,
      0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfef,
      0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff,
      0x7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7,
      0xfbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7f,
      0xbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fb,
      0xfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbf,
      0xdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfd,
      0xfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdf,
      0xeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe
    ]
private def splitPrime28Depth64D9D33AllMaskAtom4Small : ℕ :=
  0x1fe
private theorem splitPrime28Depth64D9D33AllMaskAtom4Mod (n : ℕ) :
    splitPrime28Depth64D9D33AllMaskAtom4 (n % 9) =
      splitPrime28Depth64D9D33AllMaskAtom4 n :=
  by simp only [splitPrime28Depth64D9D33AllMaskAtom4, Nat.mod_mod]
private theorem splitPrime28Depth64D9D33AllMaskAtom4Base :
    ∀ r : Fin 9,
      splitPrime28Depth64D9D33AllMaskAtom4Small.testBit r.val =
        splitPrime28Depth64D9D33AllMaskAtom4 r.val :=
  by decide +kernel
private theorem splitPrime28Depth64D9D33AllMaskAtom4Bit {j : ℕ} (hj : j < 6336) :
    splitPrime28Depth64D9D33AllMaskAtom4Word.testBit j =
      splitPrime28Depth64D9D33AllMaskAtom4 j :=
  by
  have h :=
    periodicWordWindow (word := splitPrime28Depth64D9D33AllMaskAtom4Word) (small :=
      splitPrime28Depth64D9D33AllMaskAtom4Small) (width := 9) (limit := 6336) (by decide)
      (by decide +kernel) (by decide +kernel) j hj
  exact
    h.trans
      ((splitPrime28Depth64D9D33AllMaskAtom4Base ⟨j % 9, Nat.mod_lt _ (by decide)⟩).trans
        (splitPrime28Depth64D9D33AllMaskAtom4Mod j))

theorem splitPrime28Depth64D9D33AllMaskValues (j : Fin 12672) :
    splitPrime28Depth64D9D33AllMaskDoubled.testBit j.val =
      splitPrime28Depth64D9D33AllMaskGood (j.val : ℤ) :=
  by
  rw [show
      splitPrime28Depth64D9D33AllMaskDoubled =
        splitPrime28Depth64D9D33AllMaskAtom0Word &&&
          (splitPrime28Depth64D9D33AllMaskAtom1Word |||
            splitPrime28Depth64D9D33AllMaskAtom2Word)
      by decide +kernel]
  simp only [Nat.testBit_and, Nat.testBit_or,
    splitPrime28Depth64D9D33AllMaskAtom0Bit j.isLt,
    splitPrime28Depth64D9D33AllMaskAtom1Bit j.isLt,
    splitPrime28Depth64D9D33AllMaskAtom2Bit j.isLt]
  change _ = splitPrime28Depth64D9D33.intGood (j.val : ℤ)
  rw [PeriodicTernaryRepresentation.intGood_nat]
  have h1 :
    (splitPrimePeriodicDepth oneOneTwoDepthThreePeriodic 19 9 576 (by decide) (by decide)
            (by decide) [0, 1, 4, 7] candidate28OrdinaryD9_represents).good
        j.val =
      (splitPrime28Depth64D9D33AllMaskAtom0 j.val &&
        splitPrime28Depth64D9D33AllMaskAtom1 j.val) :=
    splitPrimePeriodicDepth_good oneOneTwoDepthThreePeriodic 19 9 576 (by decide)
      (by decide) (by decide) [0, 1, 4, 7] candidate28OrdinaryD9_represents j.val
  have h2 :
    (splitPrimePeriodicDepth oneOneTwoDepthThreePeriodic 19 33 2112 (by decide)
            (by decide) (by decide)
            [0, 1, 3, 4, 7, 9, 10, 12, 13, 15, 16, 19, 22, 25, 27, 28, 31]
            candidate28OrdinaryD33_represents).good
        j.val =
      (splitPrime28Depth64D9D33AllMaskAtom0 j.val &&
        splitPrime28Depth64D9D33AllMaskAtom2 j.val) :=
    splitPrimePeriodicDepth_good oneOneTwoDepthThreePeriodic 19 33 2112 (by decide)
      (by decide) (by decide)
      [0, 1, 3, 4, 7, 9, 10, 12, 13, 15, 16, 19, 22, 25, 27, 28, 31]
      candidate28OrdinaryD33_represents j.val
  change
    _ =
      ((splitPrimePeriodicDepth oneOneTwoDepthThreePeriodic 19 9 576 (by decide)
              (by decide) (by decide) [0, 1, 4, 7] candidate28OrdinaryD9_represents).good
          j.val ||
        (splitPrimePeriodicDepth oneOneTwoDepthThreePeriodic 19 33 2112 (by decide)
              (by decide) (by decide)
              [0, 1, 3, 4, 7, 9, 10, 12, 13, 15, 16, 19, 22, 25, 27, 28, 31]
              candidate28OrdinaryD33_represents).good
          j.val)
  rw [h1, h2]
  cases splitPrime28Depth64D9D33AllMaskAtom0 j.val <;> rfl

theorem splitPrime28Depth64D9D33AllMaskGuardValid (r : Fin 6336) :
    splitPrime28Depth64D9D33AllMaskRequired.testBit r.val =
      splitPrime28Depth64D9D33AllMaskGuard r.val :=
  by
  rw [show
      splitPrime28Depth64D9D33AllMaskRequired =
        splitPrime28Depth64D9D33AllMaskAtom3Word &&&
          splitPrime28Depth64D9D33AllMaskAtom4Word
      by decide +kernel]
  simp only [Nat.testBit_and, splitPrime28Depth64D9D33AllMaskAtom3Bit r.isLt,
    splitPrime28Depth64D9D33AllMaskAtom4Bit r.isLt, splitPrime28Depth64D9D33AllMaskAtom3,
    splitPrime28Depth64D9D33AllMaskAtom4, splitPrime28Depth64D9D33AllMaskGuard,
    Bool.decide_and]

end Freely290
