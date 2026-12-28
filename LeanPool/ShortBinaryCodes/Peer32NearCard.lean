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

public import LeanPool.ShortBinaryCodes.Peer32NearOrbits

/-! Orbit cardinality and disjointness for every verified row. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Layer
open Metric
open Sep32 Sharp32 Hyper32
open Group32 (I)
open scoped Fin.CommRing
noncomputable section

variable {n k t : ℕ} {a b : X} {i j : Y}

open scoped Classical in
theorem sandwich_key (v : Valid n k) (w : Valid n t)
    (s : source k ≠ true) (z : source t ≠ true)
    (e : point n k a i = point n t b j) :
    ∃ x y, poly (wordCoeff k) = sandwich x y (poly (wordCoeff t))
      (b + doublePower j * (-(doublePower (-i)*a))) (j + -i) := by
  obtain ⟨x,y,q⟩ := collision e
  refine ⟨x,y,?_⟩
  rw [v.normal s,w.normal z,q]
  rfl

open scoped Classical in
theorem same_origin (v : Valid n k) (w : Valid n t) (z : source t = true)
    (e : point n k a i = point n t b j) : source k = true := by
  by_contra s
  obtain ⟨x,y,q⟩ := collision e
  rw [w.trivial z,mul_one,h_mul] at q
  have g := v.good s
  exact not_h _ g.zero g.one _ _
    ((v.normal s).trans (congrArg (fun p : P => ⇑p) q))

open scoped Classical in
theorem label_invariant (v : Valid n k) (w : Valid n t)
    (e : point n k a i = point n t b j) : key k = key t := by
  by_cases s : source k = true
  · have q := same_origin w v s e.symm
    simp [key,s,q]
  have z : source t ≠ true := fun p => s (same_origin v w p e)
  obtain ⟨_,_,x⟩ := sandwich_key v w s z e
  obtain ⟨_,_,y⟩ := sandwich_key w v z s e.symm
  rw [key,key,ite_eq_right s,ite_eq_right z]
  exact Nat.le_antisymm (tag_lower (v.good s) (w.good z) y).1
    (tag_lower (w.good z) (v.good s) x).1

open scoped Classical in
theorem move_unique (v : Valid n k) (s : source k ≠ true)
    (e : point n k a i = point n k b j) (ok : large k = true ∨ j = i) : a=b ∧ i=j := by
  have c := v.good s
  obtain ⟨x,y,q⟩ := sandwich_key v v s s e
  have rule := (tag_lower c c q).2 rfl
  obtain ⟨eq,m⟩ := rule (ok.imp_right (fun h => by rw [h,add_neg_cancel]))
  have ij : j=i := sub_eq_zero.mp (by rwa [sub_eq_add_neg])
  rw [eq,m] at q
  have z := scale_unique c c q
  rw [ij,mul_neg,← mul_assoc,← power_add,add_neg_cancel,
      show doublePower 0 = 1 from rfl,one_mul] at z
  exact ⟨(sub_eq_zero.mp (show b-a=0 by rwa [sub_eq_add_neg])).symm,ij.symm⟩

open scoped Classical in
/-- Set of vertices represented by a single orbit row. -/
def image (n k : ℕ) : Finset (Space 32) :=
  Finset.univ.image (fun x : X × Y => point n k x.1 x.2)

open scoped Classical in
theorem member {E : Space 32} : E ∈ image n k ↔ ∃ a i, point n k a i = E := by
  constructor
  · intro h
    obtain ⟨⟨a,i⟩,_,e⟩ := Finset.mem_image.mp h
    exact ⟨a,i,e⟩
  · rintro ⟨a,i,e⟩
    exact Finset.mem_image.mpr ⟨(a,i),Finset.mem_univ _,e⟩

open scoped Classical in
/-- Cardinality assigned to the orbit row. -/
def weight (k : ℕ) := if source k then 1 else Metric.size (large k)

open scoped Classical in
theorem mass (v : Valid n k) : (image n k).card = weight k := by
  by_cases s : source k = true
  · have eq : image n k = {side (phy n)} := by
      ext E
      rw [member,Finset.mem_singleton]
      simp only [point,v.trivial s,one_mul,fixed_h]
      constructor
      · rintro ⟨_,_,e⟩
        exact e.symm
      · exact fun e => ⟨0,0,e.symm⟩
    rw [eq,Finset.card_singleton,weight,ite_eq_left s]
  rw [weight,ite_eq_right s]
  by_cases full : large k = true
  · have inj : Function.Injective (fun z : X × Y => point n k z.1 z.2) := by
      rintro ⟨a,i⟩ ⟨b,j⟩ e
      have q := move_unique (a:=a) (i:=i) (b:=b) (j:=j) v s e (.inl full)
      exact Prod.ext q.1 q.2
    rw [image,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_prod,
        Fintype.card_fin,Fintype.card_fin,full]
    rfl
  have z := (v.2.resolve_left s).2.resolve_left full
  let g (a : X) := point n k a 0
  have inj : Function.Injective g := by
    intro a b e
    exact (move_unique (a:=a) (b:=b) (i:=0) (j:=0) v s e (.inr rfl)).1
  have eq : image n k = Finset.univ.image g := by
    ext E
    rw [member,Finset.mem_image]
    constructor
    · rintro ⟨a,i,rfl⟩
      obtain ⟨b,e⟩ := short_reduce v z a i
      exact ⟨b,Finset.mem_univ _,e.symm⟩
    · rintro ⟨a,_,e⟩
      exact ⟨a,0,e⟩
  rw [eq,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,Metric.size,
    ite_eq_right full]

end
end LeanPool.ShortBinaryCodes.General.Peer32.Layer
