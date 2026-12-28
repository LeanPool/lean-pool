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

public import LeanPool.BinaryThreeWeight.CubicClasses.TwistSlices
public import LeanPool.BinaryThreeWeight.SliceShape

/-! The two possible profiles for every cubic of total -184 on nine bits.
Every such function contains a split six-flat. No Walsh bound is used. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Twist
open Finset Bias Flats

/-- The permutations of the triples (−36, −36, −20) and (−36, −28, −28). -/
def profile (i j k : ℤ) : Prop :=
  (i = -36 ∧ j = -36 ∧ k = -20) ∨ (i = -36 ∧ j = -20 ∧ k = -36) ∨
  (i = -20 ∧ j = -36 ∧ k = -36) ∨ (i = -36 ∧ j = -28 ∧ k = -28) ∨
  (i = -28 ∧ j = -36 ∧ k = -28) ∨ (i = -28 ∧ j = -28 ∧ k = -36)

theorem six_cases (a b c : ℤ) (d : 8 ∣ b - a) (e : 8 ∣ c - a)
    (t : a + b + c = -92) (u : -36 ≤ a) (v : -36 ≤ b) (w : -36 ≤ c) : profile a b c := by
  rcases (show a = -36 ∨ a = -28 ∨ a = -20 by omega) with rfl|rfl|rfl
  · rcases (show b = -36 ∨ b = -28 ∨ b = -20 by omega) with rfl|rfl|rfl
    · exact .inl ⟨rfl,rfl,by omega⟩
    · exact .inr (.inr (.inr (.inl ⟨rfl,rfl,by omega⟩)))
    exact .inr (.inl ⟨rfl,rfl,by omega⟩)
  · rcases (show b = -36 ∨ b = -28 by omega) with rfl|rfl
    · exact .inr (.inr (.inr (.inr (.inl ⟨rfl,rfl,by omega⟩))))
    exact .inr (.inr (.inr (.inr (.inr ⟨rfl,rfl,by omega⟩))))
  exact .inr (.inr (.inl ⟨rfl,by omega,by omega⟩))

theorem patterns {g : V → ℤ} (s : IsSign g) (q : ∀ v, IsQuad (diff g v))
    (L : Six →ₗ[ZMod 2] V) (x y z : V)
    (sum : weightSum g L x + weightSum g L y + weightSum g L z = -92) :
    profile (weightSum g L x) (weightSum g L y) (weightSum g L z) := by
  have pm (v : V) : IsSign (cut g L v) := fun _ => s _
  have a := congruent (pm x) (cut_quad q L x) (pm y) (cut_pair q L x y)
  have b := congruent (pm x) (cut_quad q L x) (pm z) (cut_pair q L x z)
  unfold weightSum at *
  have r := lower (pm x) (cut_quad q L x) (by omega)
  have t := lower (pm y) (cut_quad q L y) (by omega)
  have u := lower (pm z) (cut_quad q L z) (by omega)
  exact six_cases _ _ _ a b sum r t u

open scoped Classical in
theorem profiles_at {g : V → ℤ} (s : IsSign g) (q : ∀ v, IsQuad (diff g v))
    (total : ∑ i, g i = -184) {u : V} (m : Marked g u 128) :
    ∃ (w x y z : V) (a b l : Frequency) (e : Six ≃ₗ[ZMod 2] ↥(flat a b l)),
      let f := fun v => g (w+v)
      let L := (flat a b l).subtype.comp e.toLinearMap
      Plane f u a b ∧ l u = 1 ∧ (a x=1 ∧ b x=0) ∧ (a y=0 ∧ b y=1) ∧
      (a z=1 ∧ b z=1) ∧ profile (weightSum f L x) (weightSum f L y) (weightSum f L z) := by
  obtain ⟨w,a,b,p⟩ := shift_plane s m
  let f := fun v => g (w+v)
  have sf : IsSign f := fun _ => s _
  have cq (v : V) : IsQuad (diff f v) := by
    have d : diff f v = fun x => diff g v (w+x) := by
      funext x; simp only [diff,f,add_assoc]
    rw [d]
    exact shift_quad (q v) w
  have t : ∑ x, f x = -184 := (Equiv.sum_comp (Equiv.addLeft w) g).trans total
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact m.1 (funext h)
  let l : Frequency := LinearMap.proj i
  have lu : l u = 1 := (by decide : ∀ a : ZMod 2, a≠0 → a=1) _ hi
  obtain ⟨e⟩ := coordinates p lu
  obtain ⟨x,hx⟩ := p.1 1 0
  obtain ⟨y,hy⟩ := p.1 0 1
  obtain ⟨z,hz⟩ := p.1 1 1
  exact ⟨w,x,y,z,a,b,l,e,p,lu,hx,hy,hz,
    patterns sf cq _ x y z (three_sum sf p lu t e hx hy hz)⟩

open scoped Classical in
theorem six_split (g : V → ℤ) (s : IsSign g) (q : ∀ v, IsQuad (diff g v))
    (total : ∑ i, g i = -184) :
    ∃ (L : Six →ₗ[ZMod 2] V) (x : V), Function.Injective L ∧
      SmallCubic (cut g L x) ∧ SmallCubic.Shape (cut g L x) := by
  obtain ⟨u,n,b,r⟩ := rank_two_exists g s q total
  obtain ⟨w,x,y,z,a,b,l,e,_,_,_,_,_,pr⟩ := profiles_at s q total (u:=u) ⟨n,b,r⟩
  let L := (flat a b l).subtype.comp e.toLinearMap
  have inj : Function.Injective L := fun _ _ h => e.injective (Subtype.ext h)
  have row (p : V) : weightSum (fun v => g (w+v)) L p = weightSum g L (w+p) := by
    simp [weightSum,cut,add_assoc]
  change profile (weightSum _ L x) (weightSum _ L y) (weightSum _ L z) at pr
  rw [row,row,row] at pr
  have ex : ∃ t : V, weightSum g L t = -36 := by
    rcases pr with h|h|h|h|h|h
    · exact ⟨_,h.1⟩
    · exact ⟨_,h.1⟩
    · exact ⟨_,h.2.1⟩
    · exact ⟨_,h.1⟩
    · exact ⟨_,h.2.1⟩
    exact ⟨_,h.2.2⟩
  obtain ⟨t,h⟩ := ex
  have k : SmallCubic (cut g L t) := ⟨size,dbl,fun _ => s _,cut_quad q L t,h⟩
  refine ⟨L,t,inj,k,k.shape ?_⟩
  intro v ne
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact ne (funext h)
  exact ⟨(LinearMap.proj i : Six →ₗ[ZMod 2] ZMod 2).toAddMonoidHom,
    (by decide : ∀ a : ZMod 2, a≠0 → a=1) _ hi⟩

end LeanPool.BinaryThreeWeight.Unrestricted.Twist
