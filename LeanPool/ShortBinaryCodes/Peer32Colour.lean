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

public import LeanPool.ShortBinaryCodes.Peer32Walk

/-! The full graph has a two-colouring obtained from permutation parity and parent type. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

open Equiv.Perm (sign)

variable {D E : Space 32} {p q : P}

/-- Choose opposite parities for the two standard parents. -/
def Red (D : Space 32) : Prop :=
  (∃ p, Carries D3 D p ∧ sign p = 1) ∨ (∃ p, Carries D5 D p ∧ sign p = -1)

theorem red3 (h : Carries D3 D p) : Red D ↔ sign p = 1 := by
  refine ⟨fun t => ?_, fun r => .inl ⟨p,h,r⟩⟩
  rcases t with ⟨q,a,r⟩|⟨q,a,r⟩
  · exact (sign_equal (.inl rfl) h a).trans r
  · exact (inequivalent (same (h.trans a.symm))).elim

theorem red5 (h : Carries D5 D p) : Red D ↔ sign p = -1 := by
  refine ⟨fun t => ?_, fun r => .inr ⟨p,h,r⟩⟩
  rcases t with ⟨q,a,r⟩|⟨q,a,r⟩
  · exact (inequivalent (same (a.trans h.symm))).elim
  · exact (sign_equal (.inr rfl) h a).trans r

private theorem opposite (x : ℤˣ) : x = 1 ↔ ¬ x = -1 := by
  rcases Int.units_eq_one_or x with rfl|rfl <;> decide

theorem within_split (h : Within D E) : Red D ↔ ¬ Red E := by
  obtain ⟨i,j,ne,pair⟩ := adjacent_swap h.1 h.2
  rcases h.1.1.cases with a|a
  · obtain ⟨p,hp⟩ := a.symm
    have g : Carries D3 D p := hp
    rw [red3 g,red3 (g.trans pair),map_mul,Equiv.Perm.sign_swap ne]
    rcases Int.units_eq_one_or (sign p) with r|r <;> rw [r] <;> decide
  · obtain ⟨p,hp⟩ := a.symm
    have g : Carries D5 D p := hp
    rw [red5 g,red5 (g.trans pair),map_mul,Equiv.Perm.sign_swap ne]
    rcases Int.units_eq_one_or (sign p) with r|r <;> rw [r] <;> decide

theorem cross_split (h : Across D E) (d : Equivalent D D3)
    (e : Equivalent E D5) : Red D ↔ ¬ Red E := by
  obtain ⟨p,g,v⟩ := shared_parent h.1 d e
  rw [red3 g,red5 v,map_mul,match_even,one_mul]
  exact opposite _

open scoped Classical in
theorem edge_split (h : Adj D E) : Red D ↔ ¬ Red E := by
  by_cases a : Equivalent D E
  · exact within_split ⟨h,a⟩
  rcases h.1.cases with d|d <;> rcases h.2.1.cases with e|e
  · exact (a (d.trans e.symm)).elim
  · exact cross_split ⟨h,a⟩ d e
  · rw [cross_split (Across.flip ⟨h,a⟩) e d,not_not]
  · exact (a (d.trans e.symm)).elim

open scoped Classical in
theorem bipartite : ∃ f : Space 32 → Bool, ∀ D E, Adj D E → f D ≠ f E := by
  refine ⟨fun D => decide (Red D),fun D E h => ?_⟩
  by_cases r : Red E <;> simp [edge_split h,r]

end
end LeanPool.ShortBinaryCodes.General.Peer32
