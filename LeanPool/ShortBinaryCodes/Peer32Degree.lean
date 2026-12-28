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

public import LeanPool.ShortBinaryCodes.Peer32Incidence

/-! Two kinds of edges between length-32 parents. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

variable {D E C Y : Space 32}

open scoped Classical in
/-- For a fixed vertex, identify the possible intersections with a second parent. -/
structure Table (D Y : Space 32) : Prop where
  internal : orbitSize D Y = 496
  external : orbitSize D (model 4) = 31
  same : ∀ C, Member D C → (parentCount C = 2 ∧ parentsIn D C = 2 ↔ Equivalent C Y)
  other : ∀ C, Member D C → (parentCount C = 2 ∧ parentsIn D C ≠ 2 ↔ Equivalent C (model 4))

private theorem make_table (D A X Y : Space 32) (he : Equivalent D A)
    (h : census A X Y (model 4)) (p : parentCount X = 1)
    (q : parentCount Y = 2) (r : parentsIn A Y = 2) (s : parentsIn A (model 4) = 1)
    (cover : ∀ C, Member A C → Equivalent C X ∨ Equivalent C Y ∨ Equivalent C (model 4)) :
    Table D Y := by
  have all (C : Space 32) (m : Member D C) :
      Equivalent C X ∨ Equivalent C Y ∨ Equivalent C (model 4) := by
    obtain ⟨F,hf,e⟩ := move_into m.1 m.2.1 m.2.2 he
    rcases cover F hf with g|g|g
    · exact .inl (e.trans g)
    · exact .inr (.inl (e.trans g))
    · exact .inr (.inr (e.trans g))
  have z : parentCount (model 4) = 2 := self_degree 4
  refine ⟨(orbit_congr he (Equivalent.refl _)).trans h.2.2.2.2.2.1,
          (orbit_congr he (Equivalent.refl _)).trans h.2.2.2.2.2.2,?_,?_⟩
  · intro C m
    constructor
    · rintro ⟨n,b⟩
      rcases all C m with e|e|e
      · rw [parentCount_congr e,p] at n; contradiction
      · exact e
      · rw [parents_congr he e,s] at b; contradiction
    · intro e; rw [parentCount_congr e,parents_congr he e,q,r]; exact ⟨rfl,rfl⟩
  · intro C m
    constructor
    · rintro ⟨n,b⟩
      rcases all C m with e|e|e
      · rw [parentCount_congr e,p] at n; contradiction
      · exact (b ((parents_congr he e).trans r)).elim
      · exact e
    · intro e
      exact ⟨(parentCount_congr e).trans z,by rw [parents_congr he e,s]; decide⟩

theorem table3 (he : Equivalent D D3) : Table D (model 1) :=
  make_table _ _ _ _ he census3 (self_degree 0) (self_degree 1)
    in_three.2.1 in_three.2.2 cover3

theorem table5 (he : Equivalent D D5) : Table D (model 3) :=
  make_table _ _ _ _ he census5 (self_degree 2) (self_degree 3)
    in_five.2.1 in_five.2.2 cover5

theorem table (d : Optimal D) : ∃ Y, Table D Y :=
  d.cases.elim (fun h => ⟨_,table3 h⟩) (fun h => ⟨_,table5 h⟩)

theorem shared_type (h : Adj D E) :
    ¬ Equivalent D E ↔ Equivalent (D ⊓ E) (model 4) := by
  obtain ⟨Y,t⟩ := table h.1
  rw [← t.other _ h.member,pair_equiv h,and_iff_right h.double]

open scoped Classical in
private theorem count_side (d : Optimal D) (U : Space 32 → Prop) (p : Space 32 → Prop)
    (cond : ∀ E, Adj D E → (U E ↔ p (D ⊓ E)))
    (matchC : ∀ C, Member D C → (parentCount C = 2 ∧ p C ↔ Equivalent C Y)) :
    Nat.card {E : Space 32 // Adj D E ∧ U E} = orbitSize D Y := by
  calc
    _ = Nat.card {E : Space 32 // Adj D E ∧ p (D ⊓ E)} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun E => and_congr_right (cond E))
    _ = _ := via_meet d p
    _ = orbitSize D Y := Nat.card_congr (Equiv.subtypeEquivRight fun C =>
        and_assoc.trans (and_congr_right (matchC C)))

open scoped Classical in
theorem degrees (D : Space 32) (hd : far D) (hk : Module.finrank B D = 11) :
    Nat.card {E : Space 32 // Adj D E ∧ Equivalent D E} = 496 ∧
    Nat.card {E : Space 32 // Adj D E ∧ ¬ Equivalent D E} = 31 ∧
    Nat.card {E : Space 32 // Adj D E} = 527 := by
  have d : Optimal D := ⟨hd,hk⟩
  obtain ⟨Y,t⟩ := table d
  have m := count_side d (Equivalent D) (fun C => parentsIn D C = 2)
    (fun _ g => pair_equiv g) t.same
  have n := count_side d (fun E => ¬ Equivalent D E) (fun C => parentsIn D C ≠ 2)
    (fun _ g => not_congr (pair_equiv g)) t.other
  rw [t.internal] at m
  rw [t.external] at n
  refine ⟨m,n,?_⟩
  let : Finite (Space 32) := Hyper32.finite_spaces
  have whole := Nat.card_congr (Equiv.sumCompl (fun E : {E : Space 32 // Adj D E} =>
    Equivalent D E.val))
  rw [Nat.card_sum] at whole
  have h1 : Nat.card {E : {E : Space 32 // Adj D E} // Equivalent D E.val} =
      Nat.card {E : Space 32 // Adj D E ∧ Equivalent D E} :=
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _)
  have h2 : Nat.card {E : {E : Space 32 // Adj D E} // ¬ Equivalent D E.val} =
      Nat.card {E : Space 32 // Adj D E ∧ ¬ Equivalent D E} :=
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (Adj D) (fun E => ¬ Equivalent D E))
  rw [h1,h2,m,n] at whole
  exact whole.symm

end
end LeanPool.ShortBinaryCodes.General.Peer32
