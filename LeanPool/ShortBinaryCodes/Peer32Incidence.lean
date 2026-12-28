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

public import LeanPool.ShortBinaryCodes.Hyper32Counts

/-! Incidence between optimal parents on the same set of positions. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

/-- A length-32 parent of dimension eleven and minimum distance at least twelve. -/
def Optimal (D : Space 32) : Prop := far D ∧ Module.finrank B D = 11

open scoped Classical in
/-- Distinct labelled optimal parents whose intersection has dimension ten. -/
def Adj (D E : Space 32) : Prop :=
  Optimal D ∧ Optimal E ∧ E ≠ D ∧ Module.finrank B (D ⊓ E : Space 32) = 10

variable {D E C : Space 32}

theorem Optimal.transfer (h : Optimal D) (e : Equivalent D E) : Optimal E :=
  ⟨far_congr e h.1,e.finrank.symm.trans h.2⟩

open scoped Classical in
theorem Optimal.one (h : Optimal D) : ones ∈ D :=
  (Parent32.forced D h.1 h.2).1

theorem Optimal.cases (h : Optimal D) : Equivalent D D3 ∨ Equivalent D D5 :=
  parent_exhaustion D (Parent32.forced D h.1 h.2) h.2

theorem Adj.flip (h : Adj D E) : Adj E D :=
  ⟨h.2.1,h.1,Ne.symm h.2.2.1,by rw [inf_comm]; exact h.2.2.2⟩

theorem Adj.member (h : Adj D E) : Member D (D ⊓ E) :=
  ⟨inf_le_left,h.2.2.2,Submodule.mem_inf.mpr ⟨h.1.one,h.2.1.one⟩⟩

open scoped Classical in
theorem intersection (d : Optimal D) (e : Optimal E) (ne : E ≠ D)
    (c : Member D C) (inE : C ≤ E) : D ⊓ E = C := by
  have le : C ≤ D ⊓ E := le_inf c.1 inE
  have lo := Submodule.finrank_mono le
  have hi := Submodule.finrank_mono (show D ⊓ E ≤ D from inf_le_left)
  have lt : Module.finrank B (D ⊓ E : Space 32) ≠ Module.finrank B D := by
    intro same
    have eq : D ⊓ E = D := Submodule.eq_of_le_of_finrank_eq inf_le_left same
    have de : D ≤ E := inf_eq_left.mp eq
    exact ne (Submodule.eq_of_le_of_finrank_eq de (d.2.trans e.2.symm)).symm
  rw [d.2] at lt hi
  have cap : Module.finrank B (D ⊓ E : Space 32) ≤ 10 :=
    Nat.le_of_lt_succ (lt_of_le_of_ne hi lt)
  exact (Submodule.eq_of_le_of_finrank_eq le (le_antisymm lo (cap.trans_eq c.2.1.symm))).symm

theorem small (d : Optimal D) (c : Member D C) :
    parentCount C = 1 ∨ parentCount C = 2 := by
  obtain ⟨i,hi⟩ := nine_exists C (of_parent c.2.1 d.1 d.2 c.1)
  rw [parentCount_congr hi,(entry i).2]
  exact (show ∀ k : Fin 9, degrees k = 1 ∨ degrees k = 2 by decide +kernel) i

open scoped Classical in
theorem second_unique (d : Optimal D) (c : Member D C) (n : parentCount C = 2) :
    ∃! E, Adj D E ∧ D ⊓ E = C := by
  let T := {F : Space 32 // far F ∧ Module.finrank B F = 11 ∧ C ≤ F}
  let x : T := ⟨D,d.1,d.2,c.1⟩
  obtain ⟨y,ne,hy⟩ := (Nat.card_eq_two_iff' x).mp n
  have e : Optimal y.val := ⟨y.property.1,y.property.2.1⟩
  have h : y.val ≠ D := fun g => ne (Subtype.ext g)
  have meet := intersection d e h c y.property.2.2
  refine ⟨y.val,⟨⟨d,e,h,by rw [meet,c.2.1]⟩,meet⟩,?_⟩
  rintro F ⟨hf,eq⟩
  have sub : C ≤ F := by rw [← eq]; exact inf_le_right
  let z : T := ⟨F,hf.2.1.1,hf.2.1.2,sub⟩
  exact congrArg Subtype.val (hy z (fun ez => hf.2.2.1 (congrArg Subtype.val ez)))

theorem Adj.double (h : Adj D E) : parentCount (D ⊓ E) = 2 := by
  rcases small h.1 h.member with one|two
  · let T := {F : Space 32 // far F ∧ Module.finrank B F = 11 ∧ D ⊓ E ≤ F}
    let x : T := ⟨D,h.1.1,h.1.2,inf_le_left⟩
    let y : T := ⟨E,h.2.1.1,h.2.1.2,inf_le_right⟩
    exact (h.2.2.1 (congrArg Subtype.val ((Nat.card_eq_one_iff_unique.mp one).1.elim y x))).elim
  · exact two

open scoped Classical in
theorem pair_equiv (h : Adj D E) :
    Equivalent D E ↔ parentsIn D (D ⊓ E) = 2 := by
  let F := D ⊓ E
  let U := {K : Space 32 // Equivalent K D ∧ F ≤ K}
  let x : U := ⟨D,Equivalent.refl _,inf_le_left⟩
  have fresh (z : U) (ne : z ≠ x) : z.val = E := by
    have hz := h.1.transfer z.property.1.symm
    have nz : z.val ≠ D := fun g => ne (Subtype.ext g)
    have eq := intersection h.1 hz nz h.member z.property.2
    exact (second_unique h.1 h.member h.double).unique
      ⟨⟨h.1,hz,nz,by rw [eq,h.2.2.2]⟩,eq⟩ ⟨h,rfl⟩
  constructor
  · intro same
    let y : U := ⟨E,same.symm,inf_le_right⟩
    exact (Nat.card_eq_two_iff' x).mpr ⟨y,fun e => h.2.2.1 (congrArg Subtype.val e),
      fun z nz => Subtype.ext (fresh z nz)⟩
  · intro two
    obtain ⟨z,nz,_⟩ := (Nat.card_eq_two_iff' x).mp two
    rw [← fresh z nz]; exact z.property.1.symm

open scoped Classical in
theorem via_meet (d : Optimal D) (P : Space 32 → Prop) :
    Nat.card {E : Space 32 // Adj D E ∧ P (D ⊓ E)} =
      Nat.card {C : Space 32 // (Member D C ∧ parentCount C = 2) ∧ P C} := by
  let A := {E : Space 32 // Adj D E ∧ P (D ⊓ E)}
  let T := {C : Space 32 // (Member D C ∧ parentCount C = 2) ∧ P C}
  let f (x : A) : T :=
    ⟨D ⊓ x.val,⟨x.property.1.member,x.property.1.double⟩,x.property.2⟩
  have inj : Function.Injective f := by
    intro x y eq
    have m : D ⊓ x.val = D ⊓ y.val := congrArg Subtype.val eq
    exact Subtype.ext ((second_unique d y.property.1.member y.property.1.double).unique
      ⟨x.property.1,m⟩ ⟨y.property.1,rfl⟩)
  have sur : Function.Surjective f := by
    rintro ⟨C,⟨hc,n⟩,p⟩
    obtain ⟨E,⟨h,he⟩,_⟩ := second_unique d hc n
    exact ⟨⟨E,h,by rwa [he]⟩,Subtype.ext he⟩
  exact Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)

end
end LeanPool.ShortBinaryCodes.General.Peer32
