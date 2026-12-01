/-
Copyright (c) 2026 Chris Henson and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson, Lean Pool contributors
-/

module

public import LeanPool.FiniteIntegralRelationAlgebras.Cert.Orbit

/-! # Packed permutation replay

Five-bit digits give the kernel direct access to an inverse permutation's entries.
For permutations of a finite set, bounds and a left inverse also give a right inverse.
-/

@[expose] public section

namespace RACert.PermutationReplay

/-- Pack the indices into five-bit digits for the groups on at most 32 variables. -/
def pack (indices : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun index _ rest => Nat.add index (Nat.shiftLeft rest 5))
    indices

/-- Read a five-bit index, with zero padding beyond the end. -/
def digit (packed index : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight packed (Nat.mul 5 index)) 32

private theorem shift_pack (index rest : ℕ) (bound : index < 32) :
    (index + (rest <<< 5)) >>> 5 = rest := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  change (index + rest * 32) / 32 = rest
  rw [Nat.mul_comm rest, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt bound, Nat.zero_add]

private theorem digit_pack {indices : List ℕ} (bound : ∀ i ∈ indices, i < 32) (index : ℕ) :
    digit (pack indices) index = nth 0 indices index := by
  induction indices generalizing index with
  | nil =>
    change Nat.mod (Nat.shiftRight 0 (Nat.mul 5 index)) 32 = 0
    simp
  | cons head tail ih =>
    have headBound := bound head List.mem_cons_self
    cases index with
    | zero =>
      change (head + (pack tail <<< 5)) % 32 = head
      rw [Nat.shiftLeft_eq]
      change (head + pack tail * 32) % 32 = head
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt headBound]
    | succ index =>
      change ((head + (pack tail <<< 5)) >>> (5 * (index + 1))) % 32 = nth 0 tail index
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (5 * index) 5, Nat.shiftRight_add,
        shift_pack _ _ headBound]
      exact ih (fun i hi => bound i (List.mem_cons_of_mem _ hi)) _

/-- Check bounds and the left inverse using packed permutation digits. -/
noncomputable def checkPacked (size p q : ℕ) : Bool :=
  allRange size fun index =>
    Nat.blt (digit p index) size && (Nat.blt (digit q index) size &&
      Nat.beq (digit q (digit p index)) index)

private theorem checkPacked_eq {size : ℕ} {p q : List ℕ}
    (pBound : ∀ i ∈ p, i < 32) (qBound : ∀ i ∈ q, i < 32) :
    checkPacked size (pack p) (pack q) = checkBitPerm size p q := by
  rw [Bool.eq_iff_iff, checkPacked, checkBitPerm, allRange_iff, allRange_iff]
  simp only [digit_pack pBound, digit_pack qBound, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
  constructor
  · intro checked index bound
    obtain ⟨hp, hq, inverse⟩ := checked index bound
    let forward : Fin size → Fin size := fun i => ⟨nth 0 p i, (checked i i.isLt).1⟩
    let backward : Fin size → Fin size := fun i => ⟨nth 0 q i, (checked i i.isLt).2.1⟩
    have left : Function.LeftInverse backward forward := fun i =>
      Fin.ext ((checked i i.isLt).2.2)
    have onto : Function.Surjective forward := Finite.injective_iff_surjective.mp left.injective
    have right := left.rightInverse_of_surjective onto
    exact ⟨hp, hq, inverse, congrArg Fin.val (right (⟨index, bound⟩ : Fin size))⟩
  · intro checked index bound
    exact ⟨(checked index bound).1, (checked index bound).2.1, (checked index bound).2.2.1⟩

/-- Use packed digits when every entry fits in five bits. -/
noncomputable def check (size : ℕ) (p q : List ℕ) : Bool :=
  bif p.all (fun index => Nat.blt index 32) && q.all (fun index => Nat.blt index 32) then
    checkPacked size (pack p) (pack q)
  else checkBitPerm size p q

private theorem check_eq (size : ℕ) (p q : List ℕ) :
    check size p q = checkBitPerm size p q := by
  unfold check
  cases h : p.all (fun i => Nat.blt i 32) && q.all (fun i => Nat.blt i 32) with
  | false => rfl
  | true =>
    rw [Bool.and_eq_true] at h
    obtain ⟨hp, hq⟩ := h
    exact checkPacked_eq
      (fun i hi => Nat.blt_eq.mp (List.all_eq_true.mp hp i hi))
      (fun i hi => Nat.blt_eq.mp (List.all_eq_true.mp hq i hi))

private theorem allCheck_eq (size : ℕ) (perms : List (List ℕ × List ℕ)) :
    perms.all (fun e => check size e.1 e.2) =
      perms.all (fun e => checkBitPerm size e.1 e.2) := by
  simp only [check_eq]

/-- Decide the group certificate's permutation condition with packed-index lookups. -/
noncomputable def decidablePermutations (size : ℕ) (perms : List (List ℕ × List ℕ)) :
    Decidable (perms.all (fun e => checkBitPerm size e.1 e.2) = true) :=
  decidable_of_iff (perms.all (fun e => check size e.1 e.2) = true) (by rw [allCheck_eq])

end RACert.PermutationReplay
