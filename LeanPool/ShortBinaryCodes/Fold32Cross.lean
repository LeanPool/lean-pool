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

public import LeanPool.ShortBinaryCodes.Fold32

/-!
For a code with distinct pair sums, splitting a support into two parts
can force the sum of two columns to lie outside the entire column set.
-/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Fold32
open Finset
noncomputable section

variable {n : ℕ} {C : Space n}

open scoped Classical in
private theorem unordered (hp : PairSumsDistinct C) {i j k l : Fin n}
    (ij : i ≠ j) (kl : k ≠ l)
    (eq : ∀ x : C, x.val i + x.val j = x.val k + x.val l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  rcases lt_or_gt_of_ne ij with a|a <;> rcases lt_or_gt_of_ne kl with b|b
  · exact Or.inl (hp i j k l a b eq)
  · exact Or.inr (hp i j l k a b (fun x => (eq x).trans (add_comm _ _)))
  · exact Or.inr (hp j i k l a b (fun x => (add_comm _ _).trans (eq x))).symm
  · exact Or.inl (hp j i l k a b
      (fun x => (add_comm _ _).trans ((eq x).trans (add_comm _ _)))).symm

open scoped Classical in
/-- For example, a support of size twelve admits a six-by-six split
and gives more cross pairs than the 32 available positions. -/
theorem outside_sum (hp : PairSumsDistinct C) (x : C) {r s : ℕ}
    (hs : r + s ≤ wt x.val) (many : n < r * s) :
    ∃ i j : Fin n, i ≠ j ∧ x.val i ≠ 0 ∧ x.val j ≠ 0 ∧
      ∀ k : Fin n, ∃ y : C, y.val i + y.val j ≠ y.val k := by
  let supp := univ.filter fun i => x.val i ≠ 0
  let e : Fin (wt x.val) ≃ supp := (equivFinOfCardEq (show supp.card = wt x.val from rfl)).symm
  let atPos (m : Fin (wt x.val)) := (e m).val
  have used (m) : x.val (atPos m) ≠ 0 := (mem_filter.mp (e m).property).2
  have inj : Function.Injective atPos := fun _ _ h => e.injective (Subtype.ext h)
  let left (a : Fin r) := atPos ⟨a.val, by omega⟩
  let right (b : Fin s) := atPos ⟨r + b.val, by omega⟩
  have split (a b) : left a ≠ right b := by
    intro he
    have h := congrArg Fin.val (inj he)
    change a.val = r + b.val at h
    omega
  have lt : Function.Injective left := by
    intro a c eq
    exact Fin.ext (congrArg (@Fin.val (wt x.val)) (inj eq))
  have rt : Function.Injective right := by
    intro b d eq
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (inj eq)))
  by_contra! fail
  have existsCol (z : Fin r × Fin s) :
      ∃ k : Fin n, ∀ y : C, y.val (left z.1) + y.val (right z.2) = y.val k :=
    fail _ _ (split _ _) (used _) (used _)
  let f (z : Fin r × Fin s) := Classical.choose (existsCol z)
  have spec (z : Fin r × Fin s) :
      ∀ y : C, y.val (left z.1) + y.val (right z.2) = y.val (f z) :=
    Classical.choose_spec (existsCol z)
  have one : Function.Injective f := by
    intro u v uv
    have eq (y : C) : y.val (left u.1) + y.val (right u.2) =
        y.val (left v.1) + y.val (right v.2) :=
      (spec u y).trans ((congrArg y.val uv).trans (spec v y).symm)
    rcases unordered hp (split _ _) (split _ _) eq with ⟨a,b⟩ | ⟨a,_⟩
    · exact Prod.ext (lt a) (rt b)
    · exact (split _ _ a).elim
  have small := Fintype.card_le_of_injective f one
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at small
  exact (not_le.mpr many) small

end
end LeanPool.ShortBinaryCodes.General.Fold32
