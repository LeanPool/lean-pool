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

public import LeanPool.BinaryThreeWeight.DirectionSplit
import Mathlib.Tactic.NormNum

/-! For two directions on opposite sides of the split, the period
subgroups of the two quadratic derivatives generate the whole space. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.SmallCubic
open Finset Bias
variable {G : Type} [AddCommGroup G] [Fintype G]

open scoped Classical in
theorem period_count {q : G → ℤ} (quad : IsQuad q) (pm : IsSign q)
    (nz : (∑ x, q x) ≠ 0) :
    (∑ x, q x)^2 = Fintype.card G * (Fintype.card (periods q) : ℤ) := by
  have row (v : G) : ac q v = (Fintype.card G : ℤ) * (if v ∈ periods q then 1 else 0) := by
    by_cases hv : v ∈ periods q
    · have e (x : G) : diff q v x = 1 := by
        rw [diff,hv x]
        rcases pm x with t|t <;> simp [t]
      simp [hv,ac,e]
    obtain ⟨χ,k,add,e⟩ := quad v
    have nontriv : ¬∀ x, χ x = 1 := by
      intro t
      have z (x : G) : q (x+v) = q x * diff q v 0 := by
        have b := e x
        rw [t,mul_one,diff] at b
        rcases pm x with h|h <;> rw [h] at b ⊢ <;> omega
      have d : ∑ x, q (x+v) = ∑ x, q x := Equiv.sum_comp (Equiv.addRight v) q
      simp_rw [z] at d
      rw [← sum_mul] at d
      have a := mul_left_cancel₀ nz (d.trans (mul_one _).symm)
      exact hv (show ∀ x, q (x+v) = q x from fun x => by rw [z,a,mul_one])
    obtain ⟨x,hx⟩ := Classical.not_forall.mp nontriv
    have cancel : ∑ y, χ (y+x) = ∑ y, χ y := Equiv.sum_comp (Equiv.addRight x) _
    simp only [add,(k x).resolve_left hx,mul_neg_one,sum_neg_distrib] at cancel
    unfold ac
    conv_lhs => arg 2; ext y; rw [e y]
    rw [← mul_sum,show ∑ y, χ y = 0 by omega,ite_eq_right hv,mul_zero,mul_zero]
  rw [← ac_sum]
  simp_rw [row]
  rw [← mul_sum,sum_boole,Fintype.card_subtype (fun x => x ∈ periods q)]

open scoped Classical in
theorem generation (U W Z : AddSubgroup G)
    (inter : ∀ a, a ∈ U → a ∈ W → a ∈ Z)
    (size : Fintype.card U * Fintype.card W = Fintype.card G * Fintype.card Z) :
    ∀ x : G, ∃ a ∈ U, ∃ b ∈ W, x = a+b := by
  let f (p : U × W) := p.1.val+p.2.val
  let r := Function.invFun f
  have hit (p : U × W) : f (r (f p)) = f p := Function.invFun_eq ⟨p,rfl⟩
  have d (p : U × W) : p.1.val - (r (f p)).1.val ∈ Z := by
    apply inter _ (U.sub_mem p.1.property (r (f p)).1.property)
    have e : p.1.val - (r (f p)).1.val = (r (f p)).2.val - p.2.val := by
      rw [sub_eq_sub_iff_add_eq_add,add_comm (r (f p)).2.val]
      exact (hit p).symm
    rw [e]
    exact W.sub_mem (r (f p)).2.property p.2.property
  let t (p : U × W) : G × Z := (f p,⟨_,d p⟩)
  have inj : Function.Injective t := by
    intro p q he
    have a : f p = f q := congrArg Prod.fst he
    have b : p.1.val - (r (f p)).1.val = q.1.val - (r (f q)).1.val :=
      congrArg (fun v : G × Z => v.2.val) he
    rw [a] at b
    have c := sub_left_inj.mp b
    apply Prod.ext (Subtype.ext c)
    unfold f at a
    rw [c] at a
    exact Subtype.ext (add_left_cancel a)
  have bij := (Fintype.bijective_iff_injective_and_card t).mpr
    ⟨inj,by rw [Fintype.card_prod,Fintype.card_prod,size]⟩
  intro x
  obtain ⟨p,hp⟩ := bij.2 (x,0)
  exact ⟨_,p.1.property,_,p.2.property,(congrArg Prod.fst hp).symm⟩

variable {f : G → ℤ} (h : SmallCubic f)
include h

open scoped Classical in
theorem per_card (u : G) :
    ac f u ^ 2 = 64 * (Fintype.card (periods (diff f u)) : ℤ) := by
  have pos := h.positive u
  have eq := period_count (h.quad u) (h.pm.diff_sign u) (show ac f u ≠ 0 by omega)
  rw [h.size] at eq
  exact eq

open scoped Classical in
theorem cross {u v : G} (a : ac f u = 32) (b : ac f v = 32) (c : ac f (u + v) = 16) :
    f (u+v) = f 0 * f u * f v := by
  have product (x : G) : diff f (u+v) x = diff f u x * diff f v (x+u) := by
    rw [diff,diff,diff,add_assoc]
    rcases h.pm (x+u) with e|e <;> rw [e] <;> ring
  have inter (r : G) (hr : r ∈ periods (diff f u)) (hs : r ∈ periods (diff f v)) :
      r ∈ periods (diff f (u+v)) := by
    intro x
    rw [product,product,hr x,add_right_comm,hs]
  have k (x : G) (p : ac f x = 32) : Fintype.card (periods (diff f x)) = 16 := by
    have d := h.per_card x
    rw [p] at d
    norm_num at d
    omega
  have s : Fintype.card (periods (diff f (u+v))) = 4 := by
    have d := h.per_card (u+v)
    rw [c] at d
    norm_num at d
    omega
  have gen := generation _ _ _ inter (by rw [h.size,k _ a,k _ b,s])
  have comm (x : G) : diff (diff f u) v x = diff (diff f v) u x := by
    simp only [diff,add_assoc,add_comm v u]
    ring
  have const (x : G) : diff (diff f u) v x = diff (diff f u) v 0 := by
    obtain ⟨r,hr,t,ht,e⟩ := gen x
    rw [e,comm,comm 0,diff,ht r,add_right_comm,ht]
    change diff (diff f v) u r = _
    rw [← comm,← comm]
    change diff f u r * diff f u (r+v) = diff f u 0 * diff f u (0+v)
    rw [← hr 0,zero_add,zero_add,add_comm r v,hr]
  have pos := h.positive u
  have cal (x : G) : diff f u (x+v) = diff f u x * diff (diff f u) v 0 := by
    have d := const x
    rw [diff] at d
    rcases h.pm.diff_sign u x with t|t <;> rw [t] at d ⊢ <;> omega
  have sh : (∑ x, diff f u (x+v)) = ac f u :=
    Equiv.sum_comp (Equiv.addRight v) (diff f u)
  simp_rw [cal] at sh
  rw [← sum_mul,show (∑ x, diff f u x) = 32 from a,a] at sh
  have t := cal 0
  rw [show diff (diff f u) v 0 = 1 by omega,mul_one,diff,diff,zero_add,zero_add,add_comm v u] at t
  rcases h.pm v with e|e <;> rw [e] at t ⊢ <;> omega

end LeanPool.BinaryThreeWeight.Unrestricted.SmallCubic
