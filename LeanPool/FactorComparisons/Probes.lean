/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Cycles

/-!
# Reading entries of the encoded permutations

A leading column selects the block of one permutation. A suffix of zero columns aligns the
cycles to inspect a chosen entry.
-/

@[expose] public section

namespace FactorBound.Witness
variable {t : ℕ} (ht : 2 ≤ t) (P : Family t)

/-- The initial comparison column for a chosen code. -/
def headCol (c : Code t) : Col (base t) :=
  (fun b => if b then ⟨blockStart c, start_lt ht c⟩ else ⟨1, by have := large ht; omega⟩,
   ⟨t, by unfold base; omega⟩)

/-- A common suffix of zero digits on all three tracks. -/
def zeros (r : ℕ) : List (Col (base t)) :=
  let z : Fin (base t) := ⟨0, by have := large ht; omega⟩
  List.replicate r (fun _ => z, z)

/-- The scaled query obtained after appending the suffix. -/
def patternAt (c : Code t) (r : ℕ) : Query :=
  ⟨fun b => (if b then blockStart c else 1) * base t ^ r, t * base t ^ r⟩

lemma aligned (c : Code t) (r : ℕ) :
    (headCol ht c :: zeros ht r).foldl extend initial = patternAt c r := by
  induction r with
  | zero =>
    simp only [zeros, List.replicate_zero, List.foldl_cons, List.foldl_nil, headCol, initial,
      extend, patternAt, pow_zero, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
    congr 1
    funext b
    cases b <;> rfl
  | succ r ih =>
    simp only [zeros, List.foldl_cons] at ih ⊢
    rw [List.replicate_succ', List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, extend, patternAt, Nat.add_zero,
      Nat.mul_assoc, pow_succ]

lemma red_iff {m : ℕ} (a b : Fin t) (h : t ≤ m) (r : ℕ)
    (hr : r ≡ b.val [MOD m]) : (a.val : ZMod m) = (r : ZMod m) ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff]
  constructor
  · intro ha
    exact Fin.ext ((ha.trans hr).eq_of_lt_of_lt (a.isLt.trans_le h) (b.isLt.trans_le h))
  · intro ha
    subst a
    exact hr.symm

lemma compare_block (c : Code t) (r : ℕ) (i j a : Fin t)
    (hi : r ≡ i.val [MOD t]) (hj : r ≡ j.val [MOD t + 1])
    (u : ℕ) (hu : u < base t ^ r) :
    (seq ht P ((patternAt c r).pos false + (a.val * base t ^ r + u)) =
     seq ht P ((patternAt c r).pos true + (a.val * base t ^ r + u))) ↔
      (a = i ↔ P c a = j) := by
  have L := block ht P ⟨1 + a.val, first_lt a⟩
    (by rw [source_first]; exact Option.some_ne_none _) r u hu
  have R := block ht P ⟨blockStart c + a.val, last_lt c a⟩
    (by rw [source_last]; exact Option.some_ne_none _) r u hu
  rw [source_first] at L
  rw [source_last] at R
  change (seq ht P (1 * base t ^ r + (a.val * base t ^ r + u)) =
    seq ht P (blockStart c * base t ^ r + (a.val * base t ^ r + u))) ↔ _
  rw [← Nat.add_assoc, ← Nat.add_mul, ← Nat.add_assoc, ← Nat.add_mul]
  rw [L, R]
  simp only [mark, decide_eq_decide, red_iff a i (le_refl _) r hi,
    red_iff (P c a) j (Nat.le_succ t) r hj]

/-- A suffix testing a single prescribed entry of every permutation. -/
theorem probe (hinj : ∀ c, Function.Injective (P c)) (i j : Fin t) :
    ∃ r, ∀ c, equalAt (seq ht P) ((headCol ht c :: zeros ht r).foldl extend initial) ↔
      P c i = j := by
  have co : t.Coprime (t + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right t)
  obtain ⟨r, hi, hj⟩ := Nat.chineseRemainder co i.val j.val
  have pos : 0 < base t ^ r := Nat.pow_pos (by have := large ht; omega)
  refine ⟨r, fun c => ?_⟩
  rw [aligned]
  constructor
  · intro test
    have e := (compare_block ht P c r i j i hi hj 0 pos).mp
      (test _ (by
        simpa only [patternAt, Nat.add_zero] using Nat.mul_lt_mul_of_pos_right i.isLt pos))
    exact e.mp rfl
  · intro hit x hx
    let a : Fin t := ⟨x / base t ^ r, (Nat.div_lt_iff_lt_mul pos).mpr hx⟩
    have either : a = i ↔ P c a = j := by rw [← hit]; exact (hinj c).eq_iff.symm
    have e := (compare_block ht P c r i j a hi hj _ (Nat.mod_lt x pos)).mpr either
    dsimp only [a] at e
    rw [Nat.div_add_mod'] at e
    exact e

end FactorBound.Witness
