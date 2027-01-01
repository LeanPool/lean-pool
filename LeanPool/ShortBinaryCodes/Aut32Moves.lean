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

public import LeanPool.ShortBinaryCodes.Aut32Graph
import all LeanPool.ShortBinaryCodes.Sep32Rotation

/-! Two simultaneous automorphisms of the row spaces. T translates by one,
F is the Frobenius permutation. The coordinate and generator identities are
checked directly, without field arithmetic in the hypotheses. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Group32
open Sep32

/-- Swap each pair of consecutive positions starting with an even index. -/
private def T : P where
  toFun := ![1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,14,17,16,19,18,21,20,23,22,25,24,27,26,29,28,31,30]
  invFun := ![1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,14,17,16,19,18,21,20,23,22,25,24,27,26,29,28,31,30]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The specified permutation fixing positions 0 and 1. -/
private def F : P where
  toFun := ![0,1,4,5,16,17,20,21,10,11,14,15,26,27,30,31,13,12,9,8,29,28,25,24,7,6,3,2,23,22,19,18]
  invFun := ![0,1,27,26,2,3,25,24,19,18,8,9,17,16,10,11,4,5,31,30,6,7,29,28,23,22,12,13,21,20,14,15]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem Tperiod : T ^ (1+1 : ℕ) = 1 := by
  apply Equiv.Perm.ext
  decide +kernel

private theorem Fperiod : F ^ (4+1 : ℕ) = 1 := by
  apply Equiv.Perm.ext
  decide +kernel

private theorem stable_move (A : Rows) (Q : P) {n : ℕ} (periodic : Q ^ (n + 1) = 1)
    (l : Fin 11 → List (Fin 11)) (r : ∀ j i, A j (Q i) = combination A (l j) i) :
    Q ∈ isometries (Submodule.span (ZMod 2) (Set.range A)) := by
  let S := Submodule.span (ZMod 2) (Set.range A)
  have member (xs) : combination A xs ∈ S := by
    induction xs with
    | nil => exact S.zero_mem
    | cons i xs ih => exact S.add_mem (Submodule.subset_span ⟨i,rfl⟩) ih
  have step (w : W) (hw : w ∈ S) : (fun i => w (Q i)) ∈ S := by
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hw
    have e : (fun i => (∑ j, c j • A j) (Q i)) = ∑ j, c j • combination A (l j) := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, r]
    rw [e]
    exact S.sum_mem (fun j _ => S.smul_mem (c j) (member _))
  have iterate (w : W) (hw : w ∈ S) (k : ℕ) : (fun i => w ((Q ^ k) i)) ∈ S := by
    induction k with
    | zero => exact hw
    | succ k ih => rw [pow_succ]; exact step _ ih
  intro w
  refine ⟨step w,fun h => ?_⟩
  have back := iterate _ h n
  change (fun i => w ((Q * Q ^ n) i)) ∈ S at back
  rw [← pow_succ', periodic] at back
  exact back

private theorem shift (D : Space 32) (hD : D = D3 ∨ D = D5) : T ∈ isometries D := by
  rcases hD with rfl|rfl
  · exact stable_move rows3 T Tperiod
      ![[0],[0,1],[2],[3],[4],[5],[0,5,6],[2,4,7],[2,3,5,8],[5,9],[3,5,10]] (by decide +kernel)
  · exact stable_move rows5 T Tperiod
      ![[0],[0,1],[2],[3],[4],[5],[0,3,5,6],[2,4,5,7],[4,8],[3,5,9],[2,10]] (by decide +kernel)

private theorem square (D : Space 32) (hD : D = D3 ∨ D = D5) : F ∈ isometries D := by
  rcases hD with rfl|rfl
  · exact stable_move rows3 F Fperiod
      ![[0],[1,5],[4],[2,5],[4,5],[3],[6,10],[9],[7,10],[9,10],[8]] (by decide +kernel)
  · exact stable_move rows5 F Fperiod
      ![[0],[1,5],[4],[2,5],[4,5],[3],[6,10],[9],[7,10],[9,10],[8]] (by decide +kernel)

private theorem zero_to (D : Space 32) (hD : D = D3 ∨ D = D5) (x : I) :
    ∃ g ∈ isometries D, g 0 = x := by
  by_cases hx : x = 0
  · exact ⟨1,(isometries D).one_mem,hx.symm⟩
  obtain ⟨k,rfl⟩ := reaches _ hx
  have hr : R ∈ isometries D := hD.elim (fun e => e.symm ▸ stable3) (fun e => e.symm ▸ stable5)
  exact ⟨R^k * T,(isometries D).mul_mem ((isometries D).pow_mem hr k) (shift D hD),rfl⟩

/-- The two images of 0 and 1 may be prescribed in order. -/
theorem images_pair (D : Space 32) (hD : D = D3 ∨ D = D5) (x y : I) (ne : x ≠ y) :
    ∃ g ∈ isometries D, g 0 = x ∧ g 1 = y := by
  obtain ⟨g,hg,rfl⟩ := zero_to D hD x
  obtain ⟨k,hk⟩ := reaches (g.symm y) (fun e => ne (g.symm_apply_eq.mp e).symm)
  have hr : R ∈ isometries D := hD.elim (fun e => e.symm ▸ stable3) (fun e => e.symm ▸ stable5)
  have fixes : (R ^ k) 0 = 0 := by
    clear hk
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; rfl
  refine ⟨g * R^k,(isometries D).mul_mem hg ((isometries D).pow_mem hr k),?_,?_⟩
  · rw [Equiv.Perm.mul_apply,fixes]
  · rw [Equiv.Perm.mul_apply,hk,g.apply_symm_apply]

/-- The first five powers of the fixed permutation, with or without the pair swap. -/
private def tenMoves (i : Fin 10) : P :=
  (if i.val < 5 then 1 else T) * F ^ (i.val % 5)

/-- The setwise stabilizer of the first pair realizes ten distinct images of 2. -/
theorem ten_moves (D : Space 32) (hD : D = D3 ∨ D = D5) :
    ∃ f : Fin 10 → P, (∀ i, f i ∈ isometries D ∧ PairFix (f i)) ∧
      ∀ i j, f i 2 = f j 2 → i = j := by
  refine ⟨tenMoves,?_,by decide +kernel⟩
  intro i
  refine ⟨?_,(by unfold PairFix; decide +kernel : ∀ j, PairFix (tenMoves j)) i⟩
  apply (isometries D).mul_mem _ ((isometries D).pow_mem (square D hD) _)
  split
  · exact (isometries D).one_mem
  · exact shift D hD

end LeanPool.ShortBinaryCodes.General.Group32
