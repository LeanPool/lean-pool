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

public import LeanPool.BinaryThreeWeight.CubicClasses.ThreeCuts
public import LeanPool.BinaryThreeWeight.CubicClasses.SixMaps
import Mathlib.Tactic.Ring

/-! Sort the three nonzero tags and retain the map to the two-bit quotient. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Four
open Bias Eight

/-- Linear map assigning a pair of binary coordinates to each vector. -/
abbrev Tag := V →ₗ[B] (B × B)

/-- Three nonzero tags with the third equal to the sum of the first two. -/
def tagged (T : Tag) (x y z : V) : Prop :=
  T x≠0 ∧ T y≠0 ∧ T z≠0 ∧ T x + T y = T z

theorem tagged.flip {T : Tag} {x y z : V} (h : tagged T x y z) : tagged T y x z :=
  ⟨h.2.1,h.1,h.2.2.1,(add_comm _ _).trans h.2.2.2⟩

theorem tagged.back {T : Tag} {x y z : V} (h : tagged T x y z) : tagged T x z y :=
  ⟨h.1,h.2.2.1,h.2.1,by rw [← h.2.2.2,← add_assoc,twice,zero_add]⟩

theorem tagged.move {T : Tag} {x y z : V} (h : tagged T x y z)
    {L : Twist.Six →ₗ[B] V} (flat : ∀ v, T (L v) = 0) (i j k : Twist.Six) :
    tagged T (x+L i) (y+L j) (z+L k) := by
  simpa only [tagged,map_add,flat,add_zero] using h

theorem reorder (T : Tag) (w : V → ℤ) (x y z : V) (h : tagged T x y z)
    (pr : Twist.profile (w x) (w y) (w z)) :
    ∃ a b c, tagged T a b c ∧ w a= -36 ∧
      ((w b= -28 ∧ w c= -28) ∨ (w b= -36 ∧ w c= -20)) := by
  rcases pr with p|p|p|p|p|p
  · exact ⟨x,y,z,h,p.1,.inr p.2⟩
  · exact ⟨x,z,y,h.back,p.1,.inr ⟨p.2.2,p.2.1⟩⟩
  · exact ⟨y,z,x,h.flip.back,p.2.1,.inr ⟨p.2.2,p.1⟩⟩
  · exact ⟨x,y,z,h,p.1,.inl p.2⟩
  · exact ⟨y,x,z,h.flip,p.2.1,.inl ⟨p.1,p.2.2⟩⟩
  · exact ⟨z,x,y,h.back.flip,p.2.2,.inl ⟨p.1,p.2.1⟩⟩

theorem parity_tag {g : V → ℤ} {T : Tag} {u : V} (s : IsSign g)
    (h : ∀ x, diff g u x = -1 ↔ T x = 0) (x : V) :
    g (x+u) = if T x=0 then -g x else g x := by
  have e := h x
  unfold diff at e
  rcases s x with a|a <;> rcases s (x+u) with b|b <;>
    by_cases c : T x=0 <;> simp [a,b,c] at e ⊢

/-- Linear coordinate map combining the section, its tags and the direction. -/
def embed (L : Plane →ₗ[B] V) (x y z u : V) (l : Plane →ₗ[B] B) : Chart →ₗ[B] V where
  toFun v := L v.1 + v.2.1 • (y+z) + v.2.2.1 • (x+z) + (v.2.2.2+l v.1) • u
  map_add' v w := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,add_smul]
    ac_rfl
  map_smul' c v := by rcases bits c with e|e <;> subst c <;> simp

theorem embed_bijective {T : Tag} {L : Plane →ₗ[B] V} {x y z u : V}
    (ht : tagged T x y z) (tu : T u = 0) (flat : ∀ p, T (L p) = 0)
    (trans : ∀ p (b : B), L p + b • u = 0 → p = 0 ∧ b = 0)
    (l : Plane →ₗ[B] B) : Function.Bijective (embed L x y z u l) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,?_⟩
  · rintro ⟨p,b,c,r⟩ e
    change L p + b • (y+z) + c • (x+z) + (r+l p) • u=0 at e
    have t := congrArg T e
    have h1 : T y + T z=T x := ht.flip.back.2.2.2
    have h2 : T x + T z=T y := ht.back.2.2.2
    simp only [map_add,flat,h1,h2,map_zero,map_smul,tu,smul_zero,zero_add,add_zero] at t
    rcases bits b with rfl|rfl <;> rcases bits c with rfl|rfl
    · simp only [zero_smul,add_zero] at e
      obtain ⟨rfl,h⟩ := trans _ _ e
      rw [map_zero,add_zero] at h
      subst r; rfl
    · exact (ht.2.1 (by simpa using t)).elim
    · exact (ht.1 (by simpa using t)).elim
    · exact (ht.2.2.1 (by simpa [ht.2.2.2] using t)).elim
  · rw [card]
    simp [Chart,Plane,Tri,B,Fintype.card_prod,ZMod.card]

end LeanPool.BinaryThreeWeight.Unrestricted.Four
