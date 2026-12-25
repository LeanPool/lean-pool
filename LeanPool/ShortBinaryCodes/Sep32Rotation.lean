/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.ShortBinaryCodes.Sep32Defs
public import Mathlib.GroupTheory.OrderOfElement

/-! Both row spaces are invariant under multiplication of the column
index by X in the polynomial basis. Its nonzero orbit has length 31. -/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Sep32

/-- Permutations of the 32 coordinate positions. -/
abbrev P := Equiv.Perm (Fin 32)
/-- Binary words of length 32. -/
abbrev W := Fin 32 → ZMod 2

/-- The explicit coordinate rotation fixing position zero. -/
def R : P where
  toFun := ![0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,5,7,1,3,13,15,9,11,21,23,17,19,29,31,25,27]
  invFun := ![0,18,1,19,2,16,3,17,4,22,5,23,6,20,7,21,8,26,9,27,10,24,11,25,12,30,13,31,14,28,15,29]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- Nonzero positions in the order obtained by rotating position one. -/
def orbit : Fin 31 → Fin 32 :=
  ![1,2,4,8,16,5,10,20,13,26,17,7,14,28,29,31,27,19,3,6,12,24,21,15,30,25,23,11,22,9,18]

theorem walk (k : ℕ) : (R ^ k) 1 = orbit ⟨k % 31, Nat.mod_lt k (by decide)⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have step : ∀ i, R (orbit i) = orbit (i+1) := by decide +kernel
    rw [pow_succ', Equiv.Perm.mul_apply, ih, step]
    congr 1
    apply Fin.ext
    change (k % 31 + 1) % 31 = (k + 1) % 31
    exact Nat.mod_add_mod k 31 1

theorem reaches (i : Fin 32) (hi : i ≠ 0) : ∃ k : ℕ, (R ^ k) 1 = i := by
  have h : ∀ j, j ≠ 0 → ∃ n : Fin 31, orbit n = j := by decide +kernel
  obtain ⟨n,rfl⟩ := h i hi
  exact ⟨n.val, (walk _).trans (congrArg orbit (Fin.ext (Nat.mod_eq_of_lt n.isLt)))⟩

theorem period : R ^ 31 = 1 := by
  apply Equiv.ext
  intro i
  by_cases hi : i = 0
  · subst i
    have zero (n : ℕ) : (R ^ n) 0 = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; rfl
    exact zero 31
  obtain ⟨k,rfl⟩ := reaches i hi
  rw [← Equiv.Perm.mul_apply, ← pow_add, walk, Equiv.Perm.one_apply, walk]
  congr 1
  apply Fin.ext
  change (31 + k) % 31 = k % 31
  exact Nat.add_mod_left 31 k

/-- A coordinate permutation carries membership in the first code to membership in the second. -/
def Carries (C D : Space 32) (p : P) : Prop :=
  ∀ w : W, w ∈ C ↔ (fun i => w (p i)) ∈ D

variable {C D E : Space 32} {p q : P}

theorem Carries.trans (hp : Carries C D p) (hq : Carries D E q) : Carries C E (p*q) :=
  fun w => (hp w).trans (hq _)

theorem Carries.symm (hp : Carries C D p) : Carries D C p⁻¹ := by
  intro w
  change w ∈ D ↔ (fun i => w (p.symm i)) ∈ C
  simpa only [Equiv.symm_apply_apply] using (hp (fun i => w (p.symm i))).symm

/-- Subgroup of coordinate permutations preserving the code. -/
def isometries (C : Space 32) : Subgroup P where
  carrier := {p | Carries C C p}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun hp hq => Carries.trans hp hq
  inv_mem' := fun hp => Carries.symm hp

/-- Sum of generator rows indexed by a list. -/
private def combination (A : Fin 11 → W) : List (Fin 11) → W
  | [] => 0
  | i :: is => A i + combination A is

private theorem carries_of_forward (S : Space 32) (Q : P) (hq : Q ^ 31 = 1)
    (step : ∀ w : W, w ∈ S → (fun i => w (Q i)) ∈ S) : Q ∈ isometries S := by
  have repeat_step (w : W) (hw : w ∈ S) (n : ℕ) : (fun i => w ((Q ^ n) i)) ∈ S := by
    induction n with
    | zero => exact hw
    | succ n ih => rw [pow_succ]; exact step _ ih
  intro w
  refine ⟨step w, fun h => ?_⟩
  have back := repeat_step (fun i => w (Q i)) h 30
  change (fun i => w ((Q * Q ^ 30) i)) ∈ S at back
  have hmul : Q * Q ^ 30 = 1 := (pow_succ' Q 30).symm.trans hq
  rw [hmul] at back
  exact back

private theorem stable (A : Fin 11 → W) (l : Fin 11 → List (Fin 11))
    (r : ∀ j i, A j (R i) = combination A (l j) i) :
    R ∈ isometries (Submodule.span (ZMod 2) (Set.range A)) := by
  let S := Submodule.span (ZMod 2) (Set.range A)
  have member (xs) : combination A xs ∈ S := by
    induction xs with
    | nil => exact S.zero_mem
    | cons i is ih =>
      exact S.add_mem (Submodule.subset_span ⟨i,rfl⟩) ih
  have step (w : W) (hw : w ∈ S) : (fun i => w (R i)) ∈ S := by
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hw
    have e : (fun i => (∑ j, c j • A j) (R i)) = ∑ j, c j • combination A (l j) := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, r]
    rw [e]
    exact S.sum_mem (fun j _ => S.smul_mem (c j) (member _))
  exact carries_of_forward S R period step

theorem stable3 : R ∈ isometries D3 := by
  exact stable rows3 ![[0],[5],[1],[2,5],[3],[4],[8],[9],[8,10],[6,9],[7,10]]
    (by decide +kernel)

theorem stable5 : R ∈ isometries D5 := by
  exact stable rows5 ![[0],[5],[1],[2,5],[3],[4],[6,9],[7,10],[6,8,9],[7,9,10],[8,10]]
    (by decide +kernel)

end LeanPool.ShortBinaryCodes.General.Sep32
