/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Stability.PatternBits

/-! Enumerate labelled Boolean signatures exactly once by their bit codes. -/

@[expose] public section

namespace EN.Certificate

/-- The Boolean function recorded by a bit vector of length n. -/
def signatureFromBits {n : ℕ} (pattern : Fin (2 ^ n)) : Fin n → Bool :=
  fun i => pattern.val.testBit i.val

theorem signatureFromBits_injective (n : ℕ) :
    Function.Injective (@signatureFromBits n) := by
  intro p q h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact congrFun h ⟨i, hi⟩
  · have hpow : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (p.isLt.trans_le hpow), Nat.testBit_lt_two_pow (q.isLt.trans_le
      hpow)]

theorem signatureFromBits_surjective (n : ℕ) :
    Function.Surjective (@signatureFromBits n) := by
  intro f
  refine ⟨⟨Stability.packBits n f, Stability.packBits_lt n f⟩, ?_⟩
  funext i
  exact Stability.testBit_packBits n f i

/-- Every signature appears once in increasing bit order. -/
def signatureList (n : ℕ) : List (Fin n → Bool) :=
  (List.finRange (2 ^ n)).map signatureFromBits

theorem signatureList_nodup (n : ℕ) : (signatureList n).Nodup :=
  (List.nodup_finRange _).map (signatureFromBits_injective n)

theorem mem_signatureList {n : ℕ} (f : Fin n → Bool) : f ∈ signatureList n := by
  obtain ⟨x, rfl⟩ := signatureFromBits_surjective n f
  exact List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩

end EN.Certificate
