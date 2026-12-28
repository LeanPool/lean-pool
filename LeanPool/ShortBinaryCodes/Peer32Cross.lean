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

public import LeanPool.ShortBinaryCodes.Peer32Action

/-! Exactly the heterotypic edges, without choosing an ordering of all labelled codes. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

open Equiv.Perm (sign)
variable {D E C K : Space 32} {p q : P}

/-- The common hyperplane determines the parent of each type uniquely. -/
theorem only {A : Space 32} (n : parentsIn A C = 1) (d : Equivalent D A)
    (e : Equivalent E A) (a : C ≤ D) (b : C ≤ E) : D = E := by
  let V := {F : Space 32 // Equivalent F A ∧ C ≤ F}
  let x : V := ⟨D,d,a⟩
  let y : V := ⟨E,e,b⟩
  exact congrArg (fun z : V => z.val) ((Nat.card_eq_one_iff_unique.mp n).1.elim x y)

theorem shared_parent {D E : Space 32} (h : Adj D E)
    (d : Equivalent D D3) (e : Equivalent E D5) :
    ∃ p : P, Carries D3 D p ∧ Carries D5 E (matchPerm * p) := by
  have cross : ¬ Equivalent D E := fun m => inequivalent ((d.symm.trans m).trans e)
  let C := D ⊓ E
  have t : Equivalent C (model 4) := (shared_type h).mp cross
  obtain ⟨p,hp⟩ := t.symm
  have g : Carries (cut rows3 second 5) C p := hp
  have a := act D3 p
  have b := act D5 (matchPerm * p)
  have m3 : parentsIn D3 C = 1 :=
    (parents_congr (Equivalent.refl _) t).trans in_three.2.2
  have m5 : parentsIn D5 C = 1 :=
    (parents_congr (Equivalent.refl _) t).trans in_five.2.2
  have e3 : acted D3 p = D := only m3 (same a).symm d
    (le_image g a (cut_rank rows3 good3 second 5).1) inf_le_left
  have e5 : acted D5 (matchPerm * p) = E := only m5 (same b).symm e
    (le_image (identified.trans g) b (cut_rank rows5 good5 second 5).1) inf_le_right
  rw [e3] at a
  rw [e5] at b
  exact ⟨p,a,b⟩

open scoped Classical in
theorem base_cross : Adj D3 (acted D5 matchPerm) := by
  have e := act D5 matchPerm
  have k := opt5.transfer (same e)
  have ne : acted D5 matchPerm ≠ D3 := by
    intro h
    rw [h] at e
    exact inequivalent (same e).symm
  have sub := le_image identified e (cut_rank rows5 good5 second 5).1
  have m := member_cut rows3 good3 second 5
  exact ⟨opt3,k,ne,by rw [intersection opt3 k ne m sub]; exact m.2.1⟩

theorem cross_criterion (d : Equivalent D D3) (e : Equivalent E D5) :
    Adj D E ↔ ∃ p : P, Carries D3 D p ∧ Carries D5 E (matchPerm * p) := by
  refine ⟨fun h => shared_parent h d e,?_⟩
  rintro ⟨p,hp,hq⟩
  have m := base_cross.map p
  rw [← acted_mul,fixed hp,fixed hq] at m
  exact m

theorem match_even : sign matchPerm = 1 := by
  let l : List (Fin 32 × Fin 32) :=
    [(2,29),(3,28),(4,22),(5,23),(6,11),(7,10),(8,17),(9,16),
     (10,12),(11,13),(14,26),(15,27),(16,25),(17,24),(18,22),(19,23),
     (20,27),(21,26),(28,30),(29,31)]
  have eq : matchPerm = switches l := by
    apply Equiv.Perm.ext
    unfold l; decide +kernel
  rw [eq,sign_list l (by unfold l; decide +kernel)]
  unfold l; decide +kernel

end
end LeanPool.ShortBinaryCodes.General.Peer32
