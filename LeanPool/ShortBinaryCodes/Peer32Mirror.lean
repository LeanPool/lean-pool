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

public import LeanPool.ShortBinaryCodes.Peer32Polar
public import LeanPool.ShortBinaryCodes.Peer32Neighbours
public import LeanPool.ShortBinaryCodes.Peer32Poles

/-! A graph symmetry between the two classes, induced by contragredience. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

namespace Polar
open Group32 Metric
variable {A B C D E U V : Space 32} {p q r s : P}

/-- Opposite types transported by dual coordinate changes. -/
def Mirror (D E : Space 32) : Prop :=
  ∃ A B : Space 32, ∃ p q : P, Poles A B ∧ Coupled p q ∧ Carries A D p ∧ Carries B E q

theorem Mirror.inv (z : Mirror D E) : Mirror E D := by
  obtain ⟨A,B,p,q,h,u,a,b⟩ := z
  exact ⟨B,A,q,p,h.flip,u.swap,b,a⟩

private theorem same_pole (v : Standard A) (w : Standard B)
    (h : Equivalent A B) : A = B := by
  rcases v with rfl|rfl <;> rcases w with rfl|rfl
  · rfl
  · exact (inequivalent h).elim
  · exact (inequivalent h.symm).elim
  · rfl

open scoped Classical in
private theorem other (a : Poles A B) (c : Poles A C) : B = C := by
  have e : D3 ≠ D5 := Poles.distinct (.inl ⟨rfl,rfl⟩)
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases c with ⟨u,rfl⟩|⟨u,rfl⟩
  · rfl
  · exact (e u).elim
  · exact (e u.symm).elim
  · rfl

open scoped Classical in
theorem Mirror.unique (z : Mirror D E) (y : Mirror D U) : E = U := by
  obtain ⟨A,B,p,q,h,t,a,b⟩ := z
  obtain ⟨C,F,r,s,k,u,c,d⟩ := y
  obtain rfl := same_pole h.std k.std (same (a.trans c.symm))
  obtain rfl := other h k
  have g (Y : Space 32) (l : Standard Y) : isometries Y = isometries D3 := by
    rcases l with rfl|rfl
    · rfl
    · exact (common_group card3 card5).symm
  have j : p*r⁻¹ ∈ isometries A := a.trans c.symm
  rw [g A h.std] at j
  have x := stabilizer (t.mul u.inv) j
  rw [← g B h.flip.std] at x
  have eq := (show Carries B B (q*s⁻¹) from x).trans d
  rw [inv_mul_cancel_right] at eq
  exact carries_unique_image b eq

theorem Mirror.next (z : Mirror D E) (t : Across D U) :
    ∃ V, Across E V ∧ Mirror U V := by
  obtain ⟨A,B,p,q,h,c,a,b⟩ := z
  rw [← fixed a] at t
  rw [← fixed b]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨x,rfl⟩ := neighbours35 t
    exact ⟨_,edge53 q (-x),D5,D3,_,_,.inr ⟨rfl,rfl⟩,
      aligned.mul ((semilinear x 0).mul c),act _ _,act _ _⟩
  · obtain ⟨x,rfl⟩ := neighbours53 t
    exact ⟨_,edge35 q (-x) 0,D3,D5,_,_,.inl ⟨rfl,rfl⟩,
      aligned.swap.mul ((semilinear x 0).mul c),act _ _,act _ _⟩

open scoped Classical in
/-- Choose the mirror partner when it exists and fix all other codes. -/
def reflect (D : Space 32) : Space 32 :=
  if h : ∃ E, Mirror D E then Classical.choose h else D

theorem reflected (h : Mirror D E) : reflect D = E := by
  have e : ∃ E, Mirror D E := ⟨_,h⟩
  simpa only [reflect,dite_eq_left e] using (Classical.choose_spec e).unique h

open scoped Classical in
theorem twice (D : Space 32) : reflect (reflect D) = D := by
  by_cases v : ∃ E, Mirror D E
  · obtain ⟨E,h⟩ := v
    rw [reflected h,reflected h.inv]
  · have q : reflect D = D := by simp [reflect,v]
    exact (congrArg reflect q).trans q

theorem reflect_base : reflect D3 = D5 :=
  reflected ⟨D3,D5,_,_,.inl ⟨rfl,rfl⟩,Coupled.unit,fun _ => Iff.rfl,fun _ => Iff.rfl⟩

open scoped Classical in
theorem flip_edge (h : Across D E) : Across (reflect D) (reflect E) := by
  by_cases s : ∃ U, Mirror D U
  · obtain ⟨U,k⟩ := s
    obtain ⟨V,t,b⟩ := k.next h
    rwa [reflected k,reflected b]
  · have u : ¬ ∃ V, Mirror E V := by
      rintro ⟨V,e⟩
      obtain ⟨U,_,m⟩ := e.next h.flip
      exact s ⟨U,m⟩
    simpa only [reflect,dite_eq_right s,dite_eq_right u] using h

theorem flip_walk {n : ℕ} (h : Walk n D E) : Walk n (reflect D) (reflect E) := by
  obtain ⟨f,a,b,k⟩ := h
  exact ⟨fun j => reflect (f j),congrArg reflect a,congrArg reflect b,
    fun i hi => flip_edge (k i hi)⟩

/-- The involution induced by mirror pairing. -/
def reflection : Equiv.Perm (Space 32) := ⟨reflect,reflect,twice,twice⟩

open scoped Classical in
theorem transport_count (n : ℕ) :
    Nat.card {E : Space 32 // Walk n D3 E} = Nat.card {E : Space 32 // Walk n D5 E} := by
  refine Nat.card_congr (Equiv.subtypeEquiv reflection ?_)
  intro E
  change Walk n D3 E ↔ Walk n D5 (reflect E)
  rw [← reflect_base]
  refine ⟨flip_walk,fun a => ?_⟩
  simpa only [twice] using flip_walk a

end Polar

end
end LeanPool.ShortBinaryCodes.General.Peer32
