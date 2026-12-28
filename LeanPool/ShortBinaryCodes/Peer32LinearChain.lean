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

public import LeanPool.ShortBinaryCodes.Peer32LinearBase
public import LeanPool.ShortBinaryCodes.Peer32LinearRoute

/-! A stabilizer chain proving both the order and generation. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Sep32 Group32 Sharp32 Hyper32
noncomputable section

namespace Linear

open scoped Classical in
/-- The initial segment below a power of two is a coordinate subspace. -/
abbrev Flags (n : ℕ) := {p : P // p ∈ affine ∧ ∀ x : I, x.val < n → p x = x}

/-- Coordinates at or above the next pivot. -/
abbrev Choices (a : I) := {x : I // a ≤ x}

/-- An initial segment whose entries above the pivot reduce below it by adding the pivot. -/
def Stage (a : I) (m : ℕ) : Prop :=
  a.val < m ∧ ∀ x : I, x.val < m →
    x < a ∨ x = a ∨ ((0 : I) < a ∧ (x ^^^ a) < a)

open scoped Classical in
/-- The flag count at stage `n`, together with containment in the prescribed subgroup. -/
def Bound (H : Subgroup P) (n k : ℕ) : Prop :=
  Nat.card (Flags n) = k ∧ ∀ p : Flags n, p.val ∈ H

open scoped Classical in
private theorem choices_count (a : I) : Nat.card (Choices a) = 32 - a.val := by
  rw [Nat.card_eq_fintype_card]
  exact (by decide +kernel : ∀ x : I, Fintype.card (Choices x) = 32 - x.val) a

open scoped Classical in
/-- The next pivot and the preceding fixed span force a larger fixed span. -/
private theorem extend_fixed {a : I} {m : ℕ} (step : Stage a m) (p : P)
    (hp : p ∈ affine) (fixed : ∀ x : I, x < a → p x = x) (atPivot : p a = a)
    (x : I) (hx : x.val < m) : p x = x := by
  rcases step.2 _ hx with lo|eq|⟨pos,rest⟩
  · exact fixed x lo
  · exact eq.symm ▸ atPivot
  · have h := hp (x ^^^ a) a
    have reduce : (x ^^^ a) ^^^ a = x :=
      (by decide +kernel : ∀ r s : I, (r ^^^ s) ^^^ s = r) x a
    rw [reduce,fixed _ rest,atPivot,fixed 0 pos,reduce] at h
    exact h.trans ((by decide +kernel : ∀ r : I, r ^^^ 0 = r) x)

open scoped Classical in
/-- Representatives for the images of the pivot yield a unique factorization.
The second factor fixes the full span enlarged by that pivot. -/
theorem step (H : Subgroup P) (hH : H ≤ affine) (a : I) {m k : ℕ}
    (ready : Ready H a) (span : Stage a m) (next : Bound H m k) :
    Bound H a.val ((32 - a.val) * k) := by
  choose t th tf ta using (fun z : Choices a => ready z.val z.property)
  let f (u : Choices a × Flags m) : Flags a.val :=
    ⟨t u.1 * u.2.val,affine.mul_mem (hH (th _)) u.2.property.1,by
      intro x hx
      rw [Equiv.Perm.mul_apply,u.2.property.2 x (hx.trans span.1),tf _ x hx]⟩
  have atA (z : Choices a) (p : Flags m) : (t z * p.val) a = z.val := by
    rw [Equiv.Perm.mul_apply,p.property.2 a span.1,ta]
  have inj : Function.Injective f := by
    rintro ⟨z,p⟩ ⟨w,q⟩ h
    have eq : t z * p.val = t w * q.val :=
      congrArg (fun u : Flags a.val => u.val) h
    have e := DFunLike.congr_fun eq a
    rw [atA,atA] at e
    have ez : z = w := Subtype.ext e
    subst w
    have ep : p = q := Subtype.ext (mul_left_cancel eq)
    rw [ep]
  have sur : Function.Surjective f := by
    intro p
    have ge : a ≤ p.val a := by
      by_contra! lt
      exact lt.ne (p.val.injective (p.property.2 (p.val a) lt))
    let z : Choices a := ⟨p.val a,ge⟩
    let q := (t z)⁻¹ * p.val
    have mem : q ∈ affine := affine.mul_mem (affine.inv_mem (hH (th z))) p.property.1
    have fixed (x : I) (hx : x < a) : q x = x := by
      have h : p.val x = t z x := (p.property.2 x hx).trans (tf z x hx).symm
      change (t z).symm (p.val x) = x
      rw [h,Equiv.symm_apply_apply]
    have pivot_fixed : q a = a := by
      have h : p.val a = t z a := (ta z).symm
      change (t z).symm (p.val a) = a
      rw [h,Equiv.symm_apply_apply]
    let g : Flags m := ⟨q,mem,extend_fixed span q mem fixed pivot_fixed⟩
    refine ⟨(z,g),Subtype.ext ?_⟩
    change t z * ((t z)⁻¹ * p.val) = p.val
    exact mul_inv_cancel_left _ _
  have h := Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  rw [Nat.card_prod,choices_count,next.1] at h
  refine ⟨h.symm,?_⟩
  intro p
  obtain ⟨u,rfl⟩ := sur p
  exact H.mul_mem (th _) (next.2 _)

theorem last (H : Subgroup P) : Bound H 32 1 := by
  let e : Flags 32 := ⟨1,affine.one_mem,fun _ _ => rfl⟩
  have eq (p : Flags 32) : p = e := by
    apply Subtype.ext
    apply Equiv.Perm.ext
    exact fun x => p.property.2 x x.isLt
  exact ⟨Nat.card_eq_one_iff_exists.mpr ⟨e,eq⟩,fun p => by rw [eq p]; exact H.one_mem⟩

end Linear

end
end LeanPool.ShortBinaryCodes.General.Peer32
