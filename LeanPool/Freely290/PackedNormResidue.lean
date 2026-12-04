/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.PrimeCosetRefinedTransfer

/-! # Packed norm residue -/

@[expose] public section
namespace Freely290

/-- The finite residue data for norm residue bits. -/
def normResidueBits : List ℕ → ℕ
  | [] => 0
  | a :: as => (2^a) ||| normResidueBits as

theorem normResidueBits_testBit (as : List ℕ) (k : ℕ) :
    (normResidueBits as).testBit k = as.contains k := by
  induction as with
  | nil => simp [normResidueBits]
  | cons a as ih =>
    rw [normResidueBits,Nat.testBit_or,Nat.testBit_two_pow,ih,List.contains_cons]
    by_cases h : a=k
    · subst k; simp
    · simp [h,Ne.symm h]

/-- The finite residue data for packed norm residue good. -/
def packedNormResidueGood (bits m : ℕ) (x : ℤ) : Bool := bits.testBit ((x%(m : ℤ)).toNat)

theorem packedNormResidueGood_eq (as : List ℕ) {bits : ℕ} (h : bits = normResidueBits as)
    (m : ℕ) (x : ℤ) : packedNormResidueGood bits m x = PrimeCosetLocalGood as m x := by
  simp [packedNormResidueGood,PrimeCosetLocalGood,h,normResidueBits_testBit]

end Freely290
