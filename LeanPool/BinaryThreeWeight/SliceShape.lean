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

public import LeanPool.BinaryThreeWeight.SlicePeriods
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A cubic on six binary variables with fourteen positive signs
has two complementary three-dimensional summands. The positive set
is the symmetric difference of two cosets, with one common point. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.SmallCubic
open Finset Bias
variable {G : Type} [AddCommGroup G] [Fintype G]

open scoped Classical in
/-- An eight-by-eight sign table positive on one row and column except at their intersection. -/
def Shape (f : G → ℤ) : Prop :=
  ∃ U W : AddSubgroup G, Fintype.card U = 8 ∧ Fintype.card W = 8 ∧
    Function.Bijective (fun t : U × W => t.1.val + t.2.val) ∧
    ∃ a : U, ∃ b : W, ∀ u : U, ∀ w : W,
      f (u.val + w.val) = if u = a then (if w = b then -1 else 1)
        else (if w = b then 1 else -1)

open scoped Classical in
private theorem lone {X : Type} [Fintype X] (g : X → ℤ)
    (size : Fintype.card X = 8) (pm : ∀ x, g x = 1 ∨ g x = -1)
    (total : ∑ x, g x = 6) : ∃ p : X, ∀ x, g x = if x = p then -1 else 1 := by
  have f : (univ.filter (fun x => g x = -1)).card = 1 := by
    have ng : IsSign (fun x => -g x) := by intro x; rcases pm x with h|h <;> simp [h]
    have e := ng.total
    simp only [sum_neg_distrib,total,size,plus,neg_eq_iff_eq_neg] at e
    omega
  obtain ⟨p,hp⟩ := card_eq_one.mp f
  refine ⟨p,fun x => ?_⟩
  have e : g x = -1 ↔ x = p := by
    simpa using (show x ∈ univ.filter (fun y => g y = -1) ↔ x ∈ ({p} : Finset X)
      from hp ▸ Iff.rfl)
  split
  · exact e.mpr (by assumption)
  exact (pm x).resolve_right (mt e.mp (by assumption))

private theorem factors (s i j : ℤ) (pm : s = 1 ∨ s = -1)
    (a : -8 ≤ i ∧ i ≤ 8) (b : -8 ≤ j ∧ j ≤ 8)
    (prod : s * i * j = -36) :
    ∃ r t : ℤ, (r = 1 ∨ r = -1) ∧ (t = 1 ∨ t = -1) ∧ s*r*t = -1 ∧ r*i = 6 ∧ t*j = 6 := by
  have fin : ∀ x y : Fin 17, ((x.val:ℤ)-8)*((y.val:ℤ)-8) = 36 ∨
      ((x.val:ℤ)-8)*((y.val:ℤ)-8) = -36 →
      ((x.val:ℤ)-8 = 6 ∨ (x.val:ℤ)-8 = -6) ∧
      ((y.val:ℤ)-8 = 6 ∨ (y.val:ℤ)-8 = -6) := by decide +kernel
  let x : Fin 17 := ⟨(i+8).toNat,by omega⟩
  let y : Fin 17 := ⟨(j+8).toNat,by omega⟩
  have e := fin x y
  rw [show (x.val:ℤ)-8 = i by dsimp [x]; omega,
    show (y.val:ℤ)-8 = j by dsimp [y]; omega] at e
  obtain ⟨a,b⟩ := e (by rcases pm with rfl|rfl <;> simp at prod <;> omega)
  have choose (n : ℤ) (v : n = 6 ∨ n = -6) :
      ∃ r : ℤ, (r = 1 ∨ r = -1) ∧ r*n = 6 := by
    rcases v with rfl|rfl
    · exact ⟨1,.inl rfl,by decide⟩
    exact ⟨-1,.inr rfl,by decide⟩
  obtain ⟨r,hr,rp⟩ := choose i a
  obtain ⟨t,ht,tp⟩ := choose j b
  refine ⟨r,t,hr,ht,?_,rp,tp⟩
  have eq : s*r*t*36 = -36 := by
    calc
      _ = s*r*t*((r*i)*(t*j)) := by rw [rp,tp]; ring
      _ = s*i*j := by rcases hr with rfl|rfl <;> rcases ht with rfl|rfl <;> ring
      _ = _ := prod
  omega

open scoped Classical in
private theorem addition (U W : AddSubgroup G)
    (size : Fintype.card G = 64) (hu : Fintype.card U = 8) (hw : Fintype.card W = 8)
    (dis : ∀ x, x ∈ U → x ∈ W → x = 0) :
    Function.Bijective (fun t : U × W => t.1.val + t.2.val) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by rw [Fintype.card_prod,size,hu,hw]⟩
  intro a b e
  have k : a.1.val-b.1.val = b.2.val-a.2.val := by
    rw [sub_eq_sub_iff_add_eq_add,add_comm b.2.val]
    exact e
  have inW : a.1.val-b.1.val ∈ W := by
    rw [k]
    exact W.sub_mem b.2.property a.2.property
  have t := dis _ (U.sub_mem a.1.property b.1.property) inW
  exact Prod.ext (Subtype.ext (sub_eq_zero.mp t))
    (Subtype.ext (sub_eq_zero.mp (k.symm.trans t)).symm)

variable {f : G → ℤ} (h : SmallCubic f)
include h

open scoped Classical in
theorem shape (sep : Separates G) : Shape f := by
  obtain ⟨U,W,hu,hw,dis,cover⟩ := h.split_dirs sep
  have bij := addition U W h.size hu hw dis
  have mul (x : U) (y : W) : f (x.val+y.val) = f 0 * f x.val * f y.val := by
    by_cases hx : x.val = 0
    · rcases h.pm 0 with z|z <;> simp [hx,z]
    by_cases hy : y.val = 0
    · rcases h.pm 0 with z|z <;> simp [hy,z]
    have nx : x.val ∉ W := fun e => hx (dis _ x.property e)
    have ny : y.val ∉ U := fun e => hy (dis _ e y.property)
    have zout : x.val+y.val ∉ U := fun e =>
      ny ((add_mem_cancel_left x.property).mp e)
    have wout : x.val+y.val ∉ W := fun e =>
      nx ((add_mem_cancel_right y.property).mp e)
    have ne : x.val+y.val ≠ 0 := fun e => zout (e.symm ▸ U.zero_mem)
    apply h.cross ((cover _).mpr ⟨hx,.inl x.property⟩) ((cover _).mpr ⟨hy,.inr y.property⟩)
    exact (h.profile ne).resolve_right fun k => ((cover _).mp k).2.elim zout wout
  have total : f 0 * (∑ x : U, f x.val) * (∑ y : W, f y.val) = -36 := by
    have eq := Equiv.sum_comp (Equiv.ofBijective _ bij) f
    change (∑ t : U × W, f (t.1.val + t.2.val)) = _ at eq
    rw [h.total,Fintype.sum_prod_type] at eq
    simp only [mul,← mul_sum,← sum_mul] at eq
    exact eq
  have bounds (A : AddSubgroup G) (n : Fintype.card A = 8) :
      -8 ≤ ∑ x : A, f x.val ∧ (∑ x : A, f x.val) ≤ 8 := by
    have l := sum_le_sum (s := univ) fun x (_ : x ∈ (univ : Finset A)) =>
      (show (-1:ℤ) ≤ f x.val by rcases h.pm x.val with k|k <;> omega)
    have r := sum_le_sum (s := univ) fun x (_ : x ∈ (univ : Finset A)) =>
      (show f x.val ≤ (1:ℤ) by rcases h.pm x.val with k|k <;> omega)
    norm_num [n] at l r
    exact ⟨l,r⟩
  obtain ⟨r,t,hr,ht,sgn,pr,pt⟩ := factors _ _ _ (h.pm 0) (bounds U hu) (bounds W hw) total
  have pm (n : ℤ) (hh : n = 1 ∨ n = -1) (x : G) : n*f x = 1 ∨ n*f x = -1 := by
    rcases hh with rfl|rfl <;> rcases h.pm x with k|k <;> simp [k]
  obtain ⟨a,ha⟩ := lone (fun x : U => r*f x.val) hu (fun x => pm r hr _)
    (by rw [← mul_sum]; exact pr)
  obtain ⟨b,hb⟩ := lone (fun y : W => t*f y.val) hw (fun y => pm t ht _)
    (by rw [← mul_sum]; exact pt)
  refine ⟨U,W,hu,hw,bij,a,b,?_⟩
  intro x y
  have v : f (x.val+y.val) = -((r*f x.val) * (t*f y.val)) := by
    rw [mul]
    calc
      _ = f 0 * r * t * ((r*f x.val) * (t*f y.val)) := by
        rcases hr with rfl|rfl <;> rcases ht with rfl|rfl <;> ring
      _ = _ := by rw [sgn,neg_one_mul]
  rw [v,ha,hb]
  split_ifs <;> decide

end LeanPool.BinaryThreeWeight.Unrestricted.SmallCubic
