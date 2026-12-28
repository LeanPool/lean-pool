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

public import LeanPool.ShortBinaryCodes.Hyper32MassBound

/-! Sharp orbit sizes and automorphism orders forced by three disjoint lower bounds. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hyper32
open Sharp32 Sep32 Sharp32.Orbit32 Group32
noncomputable section

/-- Disjoint equivalence classes inside a common ambient code. -/
private theorem three_partition (D X Y Z : Space 32) (xy : ¬ Equivalent X Y)
    (xz : ¬ Equivalent X Z) (yz : ¬ Equivalent Y Z) :
    (orbitSize D X + (orbitSize D Y + orbitSize D Z) ≤
      Nat.card {C : Space 32 // Member D C}) ∧
    (Nat.card {C : Space 32 // Member D C} ≤ orbitSize D X + (orbitSize D Y + orbitSize D Z) →
      ∀ C, Member D C → Equivalent C X ∨ Equivalent C Y ∨ Equivalent C Z) := by
  let : Finite (Space 32) := finite_spaces
  let M := {C : Space 32 // Member D C}
  let A (C : Space 32) := {E : Space 32 // Member D E ∧ Equivalent E C}
  let a (C : Space 32) (x : A C) : M := ⟨x.val,x.property.1⟩
  let f : A X ⊕ A Y ⊕ A Z → M := Sum.elim (a X) (Sum.elim (a Y) (a Z))
  have sep {C E : Space 32} (x : A C) (y : A E) (ne : ¬ Equivalent C E)
      (e : x.val = y.val) : False := by
    have he := x.property.2
    rw [e] at he
    exact ne (he.symm.trans y.property.2)
  have inj : Function.Injective f := by
    rintro (x|y|z) (x'|y'|z') h
    · have e : x = x' := Subtype.ext (congrArg (fun v : M => v.val) h)
      rw [e]
    · exact (sep x y' xy (congrArg Subtype.val h)).elim
    · exact (sep x z' xz (congrArg Subtype.val h)).elim
    · exact (sep x' y xy (congrArg Subtype.val h.symm)).elim
    · have e : y = y' := Subtype.ext (congrArg (fun v : M => v.val) h)
      rw [e]
    · exact (sep y z' yz (congrArg Subtype.val h)).elim
    · exact (sep x' z xz (congrArg Subtype.val h.symm)).elim
    · exact (sep y' z yz (congrArg Subtype.val h.symm)).elim
    · have e : z = z' := Subtype.ext (congrArg (fun v : M => v.val) h)
      rw [e]
  have e := Nat.card_le_card_of_injective f inj
  rw [Nat.card_sum,Nat.card_sum] at e
  refine ⟨e,?_⟩
  intro bound C hc
  have m : Nat.card M ≤ Nat.card (A X ⊕ A Y ⊕ A Z) := by
    rw [Nat.card_sum,Nat.card_sum]
    exact bound
  have sur := (inj.bijective_of_nat_card_le m).2
  obtain ⟨x,h⟩ := sur ⟨C,hc⟩
  rcases x with x|y|z
  · have hx : x.val = C := congrArg Subtype.val h
    exact .inl (hx ▸ x.property.2)
  · have hy : y.val = C := congrArg Subtype.val h
    exact .inr (.inl (hy ▸ y.property.2))
  · have hz : z.val = C := congrArg Subtype.val h
    exact .inr (.inr (hz ▸ z.property.2))

theorem three_bound (D X Y Z : Space 32) (xy : ¬ Equivalent X Y)
    (xz : ¬ Equivalent X Z) (yz : ¬ Equivalent Y Z) :
    orbitSize D X + (orbitSize D Y + orbitSize D Z) ≤
      Nat.card {C : Space 32 // Member D C} :=
  (three_partition D X Y Z xy xz yz).1

/-- Equality of the lower bounds gives the classification independently
of any choice of quotient-coordinate normal forms. -/
theorem three_cover (D X Y Z : Space 32) (xy : ¬ Equivalent X Y)
    (xz : ¬ Equivalent X Z) (yz : ¬ Equivalent Y Z)
    (total : Nat.card {C : Space 32 // Member D C} = 1023)
    (hs : orbitSize D X = 496 ∧ orbitSize D Y = 496 ∧ orbitSize D Z = 31)
    (C : Space 32) (hc : Member D C) :
    Equivalent C X ∨ Equivalent C Y ∨ Equivalent C Z := by
  exact (three_partition D X Y Z xy xz yz).2
    (by rw [total,hs.1,hs.2.1,hs.2.2]) C hc

private theorem numerics (a b c x y z u v w : ℕ)
    (sum : a + (b + c) ≤ 1023)
    (ex : a * x = u * 4960) (ey : b * y = v * 4960) (ez : c * z = w * 4960)
    (bx : x ≤ 10) (by' : y ≤ 20) (bz : z ≤ 160)
    (pu : 1 ≤ u) (pv : 2 ≤ v) (pw : 1 ≤ w) :
    x = 10 ∧ y = 20 ∧ z = 160 ∧ a = 496 ∧ b = 496 ∧ c = 31 := by
  have hx := ex.symm.trans_le (Nat.mul_le_mul_left a bx)
  have hy := ey.symm.trans_le (Nat.mul_le_mul_left b by')
  have hz := ez.symm.trans_le (Nat.mul_le_mul_left c bz)
  have ha : a = 496 := by omega
  have hb : b = 496 := by omega
  have hc : c = 31 := by omega
  rw [ha] at ex
  rw [hb] at ey
  rw [hc] at ez
  exact ⟨by omega,by omega,by omega,ha,hb,hc⟩

/-- It suffices to exhibit one embedding for X and Z and two for Y.
The three resulting lower bounds fill all 1023 positions. -/
theorem three_mass (r : Rows) (hr : Good r) (hd : order (parent r) = 4960)
    (X Y Z : Space 32)
    (hx : Member (parent r) X) (hy : Member (parent r) Y) (hz : Member (parent r) Z)
    (xy : ¬ Equivalent X Y) (xz : ¬ Equivalent X Z) (yz : ¬ Equivalent Y Z)
    (bx : order X ≤ 10) (by' : order Y ≤ 20) (bz : order Z ≤ 160)
    (bad : ∃ p : P, Carries Y Y p ∧ ¬ Carries (parent r) (parent r) p) :
    Nat.card {C : Space 32 // Member (parent r) C} = 1023 ∧
    order X = 10 ∧ order Y = 20 ∧ order Z = 160 ∧
    orbitSize (parent r) X = 496 ∧ orbitSize (parent r) Y = 496 ∧
    orbitSize (parent r) Z = 31 := by
  have total := count_internal r hr
  have bound := (three_bound (parent r) X Y Z xy xz yz).trans_eq total
  have a := flag_mass (parent r) X hx.2.1 hx.2.2
  have b := flag_mass (parent r) Y hy.2.1 hy.2.2
  have c := flag_mass (parent r) Z hz.2.1 hz.2.2
  rw [hd] at a b c
  exact ⟨total,numerics _ _ _ _ _ _ _ _ _ bound a b c bx by' bz
    (parents_pos hx.1) (parents_two hy.1 bad) (parents_pos hz.1)⟩

/-- Read back the number of parent codes on the labelled positions. -/
theorem three_parents (D X Y Z : Space 32) (hd : order D = 4960)
    (hx : Member D X) (hy : Member D Y) (hz : Member D Z)
    (h : order X = 10 ∧ order Y = 20 ∧ order Z = 160 ∧
      orbitSize D X = 496 ∧ orbitSize D Y = 496 ∧ orbitSize D Z = 31) :
    parentsIn D X = 1 ∧ parentsIn D Y = 2 ∧ parentsIn D Z = 1 := by
  obtain ⟨x,y,z,i,j,k⟩ := h
  have a := flag_mass D X hx.2.1 hx.2.2
  have b := flag_mass D Y hy.2.1 hy.2.2
  have c := flag_mass D Z hz.2.1 hz.2.2
  rw [hd,x,i] at a
  rw [hd,y,j] at b
  rw [hd,z,k] at c
  omega

end
end LeanPool.ShortBinaryCodes.General.Hyper32
