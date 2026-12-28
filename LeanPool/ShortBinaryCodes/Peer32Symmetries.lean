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

public import LeanPool.ShortBinaryCodes.Peer32Rigidity

/-! Counting all graph automorphisms of a component, extended by the identity. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

namespace Squares
open Metric Group32
open scoped Fin.CommRing

/-- Oriented edges starting in the base component. -/
abbrev Flag := {z : Space 32 × Space 32 // basePart z.1 ∧ Across z.1 z.2}

open scoped Classical in
theorem flag_total : Nat.card Flag = 129024 * 31 := by
  let : Finite (Space 32) := Hyper32.finite_spaces
  let S := {D : Space 32 // basePart D}
  let : Fintype S := Fintype.ofFinite _
  let T (D : S) := {E : Space 32 // Across D.val E}
  let e : (Σ D : S, T D) ≃ Flag := {
    toFun := fun ⟨D,E⟩ => ⟨(D.val,E.val),D.property,E.property⟩
    invFun := fun x => ⟨⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have a (D : S) : Nat.card (T D) = 31 := by
    have od := D.property.elim (fun a => orbit.opt a opt3) (fun a => orbit.opt a opt5)
    exact (degrees D.val od.1 od.2).2.1
  have q : Fintype.card S = 129024 := (Nat.card_eq_fintype_card.symm).trans base_count
  rw [← Nat.card_congr e,Nat.card_sigma]
  simp only [a,Finset.sum_const,Finset.card_univ,q,smul_eq_mul]

theorem flag_choice (z : Flag) : ∃ f : Equiv.Perm (Space 32),
    Iso f ∧ f D3 = z.val.1 ∧ f (left 0) = z.val.2 := by
  obtain ⟨f,a,b,t⟩ := any_pair z.property.2
  exact ⟨f,t,a,by rwa [left_zero]⟩

open scoped Classical in
theorem all_symmetries :
    Nat.card {f : Equiv.Perm (Space 32) // Supported f} = 19998720 := by
  let : Finite (Space 32) := Hyper32.finite_spaces
  choose k h using flag_choice
  have realize (z : Flag × Y) : ∃ f : {f : Equiv.Perm (Space 32) // Supported f},
      ∀ C, basePart C → f.val C = k z.1 (turn z.2 C) := by
    have g := iso_seq (show Iso (turn z.2) from iso_move _) (h z.1).1
    have q : basePart ((turn z.2).trans (k z.1) D3) := by
      rw [Equiv.trans_apply,turn_at,(h z.1).2.1]
      exact z.1.property.1
    obtain ⟨f,u,v⟩ := cut g q
    exact ⟨⟨f,u⟩,v⟩
  choose t u using realize
  have fv (z : Flag × Y) :
      ((t z).val D3,(t z).val (left 0)) = z.1.val := by
    rw [u _ _ base_D3,turn_at,u _ _ (base_left _),turn_edge,(h z.1).2.1,(h z.1).2.2]
  have inj : Function.Injective t := by
    rintro ⟨z,b⟩ ⟨w,c⟩ e
    have v : z.val = w.val := by rw [← fv (z,b),← fv (w,c),e]
    obtain rfl := Subtype.ext v
    have r := u (z,b) _ (base_left 1)
    rw [e,u _ _ (base_left _)] at r
    have a : turn c (left 1) = turn b (left 1) := (k z).injective r
    rw [turn_left,turn_left,mul_one,mul_one] at a
    have d := (by decide +kernel : ∀ i j : Y, doublePower i = doublePower j → i = j)
      _ _ (left_inj a)
    rw [d]
  have sur : Function.Surjective t := by
    rintro ⟨f,s⟩
    let z : Flag := ⟨(f D3,f (left 0)),stays s base_D3,(s.1 _ _).mp (left_edge 0)⟩
    obtain ⟨c,w⟩ := root_det s.1 (h z).1 (h z).2.1.symm (h z).2.2.symm
    refine ⟨(z,c),Subtype.ext (Equiv.ext ?_)⟩
    intro C
    change (t (z,c)).val C = f C
    by_cases p : basePart C
    · exact (u _ _ p).trans (w _ p).symm
    · rw [(t (z,c)).property.2 _ p,s.2 _ p]
  rw [← Nat.card_eq_of_bijective t ⟨inj,sur⟩,Nat.card_prod,flag_total,Nat.card_fin]

end Squares

end
end LeanPool.ShortBinaryCodes.General.Peer32
