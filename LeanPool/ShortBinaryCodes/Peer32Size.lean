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

public import LeanPool.ShortBinaryCodes.Peer32Across

/-! Each component for the edges between different classes has 129024 vertices. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

open Group32 Relation

variable {A D E : Space 32} {p : P}

open scoped Classical in
theorem orbit_count (h : Standard A) : Nat.card {D : Space 32 // orbit A D} = 64512 := by
  let T := {D : Space 32 // orbit A D}
  have lift (x : T) : ∃ p ∈ affine, Carries A x.val p := x.property
  let g (x : T) := Classical.choose (lift x)
  have ag (x : T) : g x ∈ affine := (Classical.choose_spec (lift x)).1
  have hg (x : T) : Carries A x.val (g x) := (Classical.choose_spec (lift x)).2
  let f : T × isometries A → affine :=
    fun x => ⟨x.2.val * g x.1,affine.mul_mem (standard_affine h x.2.property) (ag x.1)⟩
  have inj : Function.Injective f := by
    rintro ⟨X,u⟩ ⟨Y,v⟩ eq
    have e : u.val * g X = v.val * g Y := congrArg Subtype.val eq
    have a : Carries A X.val (u.val * g X) := Carries.trans u.property (hg X)
    rw [e] at a
    have b : X = Y := Subtype.ext (carries_unique_image a (Carries.trans v.property (hg Y)))
    subst Y
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel e))
  have surj : Function.Surjective f := by
    rintro ⟨p,hp⟩
    let X : T := ⟨acted A p,p,hp,act _ _⟩
    let u : isometries A := ⟨_,(act A p).trans (hg X).symm⟩
    refine ⟨(X,u),Subtype.ext ?_⟩
    change p * (g X)⁻¹ * g X = p
    rw [inv_mul_cancel_right]
  have k : Nat.card (isometries A) = 4960 := by
    rcases h with rfl|rfl
    · exact card3
    · exact card5
  have e := Nat.card_eq_of_bijective f ⟨inj,surj⟩
  rw [Nat.card_prod,k,affine_size] at e
  change Nat.card T = 64512
  omega

theorem orbit_disjoint (h : orbit D3 D) (g : orbit D5 D) : False :=
  inequivalent (h.equiv.trans g.equiv.symm)

theorem type_iff (A : Space 32) (h : Standard A) (D : Space 32) :
    orbit A D ↔ basePart D ∧ Equivalent D A := by
  rcases h with rfl|rfl
  · refine ⟨fun r => ⟨.inl r,r.equiv.symm⟩,?_⟩
    rintro ⟨s|s,e⟩
    · exact s
    · exact (inequivalent (s.equiv.trans e).symm).elim
  · refine ⟨fun r => ⟨.inr r,r.equiv.symm⟩,?_⟩
    rintro ⟨s|s,e⟩
    · exact (inequivalent (s.equiv.trans e)).elim
    · exact s

theorem base_count : Nat.card {D : Space 32 // basePart D} = 129024 := by
  let : Finite (Space 32) := Hyper32.finite_spaces
  let X := {D : Space 32 // orbit D3 D}
  let Y := {D : Space 32 // orbit D5 D}
  let T := {D : Space 32 // basePart D}
  let f : X ⊕ Y → T := Sum.elim (fun a => ⟨a.val,.inl a.property⟩)
    (fun b => ⟨b.val,.inr b.property⟩)
  have inj : Function.Injective f := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : T => z.val) h))
    · have e : a.val = b.val := congrArg Subtype.val h
      exact (orbit_disjoint (e ▸ a.property) b.property).elim
    · have e : a.val = b.val := congrArg Subtype.val h
      exact (orbit_disjoint b.property (e ▸ a.property)).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun z : T => z.val) h))
  have surj : Function.Surjective f := by
    rintro ⟨D,h|h⟩
    · exact ⟨.inl ⟨D,h⟩,rfl⟩
    · exact ⟨.inr ⟨D,h⟩,rfl⟩
  have e := Nat.card_eq_of_bijective f ⟨inj,surj⟩
  rw [Nat.card_sum] at e
  have x : Nat.card X = 64512 := orbit_count (.inl rfl)
  have y : Nat.card Y = 64512 := orbit_count (.inr rfl)
  rw [x,y] at e
  exact e.symm

theorem across_transport (p : P) :
    ReflTransGen Across (acted D p) (acted E p) ↔ ReflTransGen Across D E := by
  refine ⟨fun h => ?_,fun h => reach_move h p⟩
  have t := reach_move h p⁻¹
  rwa [← acted_mul,← acted_mul,mul_inv_cancel,acted_id,acted_id] at t

open scoped Classical in
theorem part_count (D : Space 32) (h : Optimal D) :
    Nat.card {E : Space 32 // ReflTransGen Across D E} = 129024 := by
  obtain ⟨p,g⟩ : ∃ p : P, ReflTransGen Across D3 (acted D p) := by
    rcases h.cases with ⟨p,hp⟩|⟨p,hp⟩
    · exact ⟨p,by rw [fixed (show Carries D D3 p from hp)]⟩
    · exact ⟨p,by rw [fixed (show Carries D D5 p from hp)]; exact reach_five⟩
  let f : Space 32 ≃ Space 32 := {
    toFun := fun E => acted E p
    invFun := fun E => acted E p⁻¹
    left_inv := fun E => by dsimp only; rw [← acted_mul,mul_inv_cancel,acted_id]
    right_inv := fun E => by dsimp only; rw [← acted_mul,inv_mul_cancel,acted_id]
  }
  have ok (E : Space 32) : ReflTransGen Across D E ↔ basePart (f E) := by
    change _ ↔ basePart (acted E p)
    rw [← component_base,← across_transport p (D:=D) (E:=E)]
    exact ⟨g.trans,(reach_swap g).trans⟩
  exact (Nat.card_congr (Equiv.subtypeEquiv f ok)).trans base_count

end
end LeanPool.ShortBinaryCodes.General.Peer32
