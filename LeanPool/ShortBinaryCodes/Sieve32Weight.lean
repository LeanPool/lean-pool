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

public import LeanPool.ShortBinaryCodes.Sieve32Visit

/-! From the packed hit certificate to a weight-twenty witness. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Sieve32
open Finset Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32
noncomputable section

open scoped Classical in
/-- Indicator that the given word vanishes in a particular position. -/
def tally (u : W) (i : I) : ℕ := if u i = 0 then 1 else 0

open scoped Classical in
/-- Every lane records the zero positions of a weight-twenty word of the code. -/
def Accurate (D : Space 32) (a : ℕ) : Prop :=
  ∀ j : Lane, ∃ u ∈ D, wt u = 20 ∧ ∀ i : I, pack (rowAt a i.val) 1 (tally u i) j

open scoped Classical in
private theorem shifted {a : ℕ} {u : W} {j : Lane}
    (h : ∀ i : I, pack (rowAt a i.val) 1 (tally u i) j)
    (s : Finset I) (b : ℕ) (init : pack (b * one) b b j) (small : b + s.card < 15) :
    pack (b * one + ∑ i ∈ s, rowAt a i.val) (b + s.card) (b + ∑ i ∈ s, tally u i) j := by
  induction s using Finset.induction_on with
  | empty => simpa using init
  | @insert i t hn ih =>
    rw [card_insert_of_notMem hn,← add_assoc] at small
    have g := add_pack (ih (by omega)) (h i) small
    rw [sum_insert hn,sum_insert hn,card_insert_of_notMem hn,
      add_comm (rowAt a i.val),add_comm (tally u i),← add_assoc,← add_assoc,← add_assoc]
    exact g

open scoped Classical in
theorem witness (D : Space 32) {a : ℕ} (data : Accurate D a) (s : Finset I)
    (nz : 0 ∉ s) (pos : 1 ∈ s) (b : ℕ) (small : b + s.card < 15)
    (init : ∀ j : Lane, pack (b * one) b b j)
    (ok : visit a 30 (s.card - 1) (seed a b)) :
    ∃ u ∈ D, wt u = 20 ∧ 8 ≤ b + ∑ i ∈ s, tally u i := by
  rw [← card_erase_of_mem pos] at ok
  have bounds : ∀ i ∈ s.erase 1, 2 ≤ i.val ∧ i.val ≤ 30+1 := by
    intro i hi
    obtain ⟨ne,m⟩ := mem_erase.mp hi
    have ni : i ≠ 0 := fun g => nz (g ▸ m)
    have zn : i.val ≠ 0 := fun e => ni (Fin.ext e)
    have on : i.val ≠ 1 := fun e => ne (Fin.ext e)
    omega
  obtain ⟨t,st,g⟩ := trace_hit a _ _ _ bounds ok
  have non : 1 ∉ t := fun m => (mem_erase.mp (st m)).1 rfl
  have sub : insert 1 t ⊆ s := insert_subset pos (st.trans (erase_subset _ _))
  obtain ⟨j,p⟩ := exists_high g
  obtain ⟨u,hu,hw,row⟩ := data j
  have m := shifted row (insert 1 t) b (init j)
    (lt_of_le_of_lt (Nat.add_le_add_left (card_le_card sub) _) small)
  unfold seed at p
  have z := m.2.1
  rw [sum_insert non,← add_assoc,show (1 : I).val = 1 from rfl] at z
  rw [z] at p
  exact ⟨u,hu,hw,p.trans (Nat.add_le_add_left (sum_le_sum_of_subset sub) _)⟩

open scoped Classical in
theorem witnesses (D : Space 32) {a : ℕ} (data : Accurate D a) (ok : pass a)
    (s : Finset I) (nz : 0 ∉ s) (pos : 1 ∈ s)
    (hc : s.card = 3 ∨ s.card = 5 ∨ s.card = 7) :
    ∃ u ∈ D, wt u = 20 ∧ s.card + 3 ≤ 2 * ∑ i ∈ s, tally u i := by
  rcases hc with h|h|h
  · obtain ⟨u,hu,hw,p⟩ := witness D data s nz pos 5 (by omega) (by decide +kernel)
      (by rw [h]; exact ok.1)
    exact ⟨u,hu,hw,by omega⟩
  · obtain ⟨u,hu,hw,p⟩ := witness D data s nz pos 4 (by omega) (by decide +kernel)
      (by rw [h]; exact ok.2.1)
    exact ⟨u,hu,hw,by omega⟩
  · obtain ⟨u,hu,hw,p⟩ := witness D data s nz pos 3 (by omega) (by decide +kernel)
      (by rw [h]; exact ok.2.2)
    exact ⟨u,hu,hw,by omega⟩

end
end LeanPool.ShortBinaryCodes.General.Sieve32
