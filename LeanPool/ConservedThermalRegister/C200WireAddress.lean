/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200CircuitJoin

/-! # Native tuple indexing is concatenation/slicing, not an exponential address oracle -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 Finset

/-- Construct an address by adjoining coordinates of exactly L bits each, in
original low-to-high little-endian report order. -/
def flatten (L : ℕ) : (r : ℕ) → (Fin r → G L) → List Bool
  | 0, _ => []
  | r + 1, f => word L (f 0).val ++ flatten L r (fun i => f i.succ)

/-- Little-endian concatenation shifts only the upper part by the first length. -/
theorem value_append (a b : List Bool) : value (a ++ b) = value a + 2 ^ a.length * value b :=
  by
  induction a with
  | nil => simp [value]
  | cons x xs ih => simp [value, ih, pow_succ]; ring

/-- Concatenation has exactly rL bits and the array address is the true
index used by every DP lookup. Cutting the result into limbs is therefore its inverse. -/
theorem flatten_spec (L r : ℕ) (f : Fin r → G L) :
    (flatten L r f).length = r * L ∧
      value (flatten L r f) = ∑ i : Fin r, (f i).val * (2 ^ L) ^ i.val :=
  by
  induction r with
  | zero => simp [flatten, value]
  | succ r ih =>
    obtain ⟨len, h⟩ := ih (fun i => f i.succ)
    have wordOK := word_spec L (f 0).val (f 0).val_lt
    constructor
    · simp [flatten, wordOK.2, len, Nat.add_mul, Nat.add_comm]
    · rw [Fin.sum_univ_succ, flatten, value_append, h, wordOK.1, wordOK.2]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
      congr 1; apply sum_congr rfl; intro i _; ring

/-- Exact mixed-radix address in the real native K-vector array; writing it
requires only O(KL) bits. No evaluation of a large general-precision base power. -/
theorem native_wire_index (L k : ℕ) (v : Bundle L k) :
    value (flatten L (k + 1) v) = ((nativeAlphabet L k).index v).val :=
  by
  rw [(flatten_spec L (k + 1) v).2]
  rfl

/-- Removing a fixed prefix is a right shift on unsigned registers. -/
theorem drop_value (a : List Bool) (j : ℕ) : value (a.drop j) = value a / 2 ^ j :=
  by
  have e := split_value a j
  have b : value (a.take j) < 2 ^ j :=
    (value_fits _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by simp))
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt b, Nat.zero_add]

/-- The inverse native label is the original unsigned j-th limb, obtained by
dropping jL bits then masking L more. -/
theorem native_wire_label (L k : ℕ) (i : Fin (nativeAlphabet L k).size) (j : Fin (k + 1)) :
    let bits := word ((k + 1) * L) i.val
    value ((bits.drop (j.val * L)).take L) = ((nativeAlphabet L k).label i j).val :=
  by
  intro bits
  have fit : i.val < 2 ^ ((k + 1) * L) := by
    simpa [nativeAlphabet, pow_mul, Nat.mul_comm] using i.isLt
  rw [mask_value, drop_value, (word_spec _ _ fit).1]
  let v := finFunctionFinEquiv.symm i j
  have lhs : v.val = (i.val / (2 ^ L) ^ j.val) % (2 ^ L) := rfl
  change _ = ((v.val : G L)).val
  rw [ZMod.val_natCast_of_lt v.isLt, lhs, Nat.mul_comm j.val L, pow_mul]

end C200.Coding.InnerBits
