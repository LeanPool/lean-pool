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

public import LeanPool.BinaryThreeWeight.SliceCore
public import LeanPool.BinaryThreeWeight.SliceLocal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Global bounds for sums on translates of the marked radical. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Flats
open Finset Bias

variable {H : AddSubgroup V}

/-- The restriction of `f` to the coset of `H` through `x`, expressed on `H`. -/
def onCoset (H : AddSubgroup V) (f : V → ℤ) (x : V) (h : H) := f (x+h.val)
open scoped Classical in
/-- Sum of `f` over the coset of `H` through `x`. -/
noncomputable def mass (H : AddSubgroup V) (f : V → ℤ) (x : V) :=
  ∑ h : H, onCoset H f x h

open scoped Classical in
theorem mass_total (size : Fintype.card H = 32) (f : V → ℤ) :
    ∑ x, mass H f x = 32 * ∑ x, f x := by
  have sh (h : H) : ∑ x, onCoset H f x h = ∑ x, f x := Equiv.sum_comp (Equiv.addRight h.val) _
  unfold mass
  rw [sum_comm]
  simp only [sh,sum_const,card_univ,size,nsmul_eq_mul]
  norm_num

open scoped Classical in
theorem ac_onCoset (f : V → ℤ) (x : V) (p : H) :
    ac (onCoset H f x) p = mass H (diff f p.val) x := by
  simp only [ac,diff,mass,onCoset,AddSubgroup.coe_add,add_assoc]

open scoped Classical in
theorem mass_square (size : Fintype.card H = 32) (f : V → ℤ) :
    ∑ x, (mass H f x)^2 = 32 * ∑ p : H, ac f p.val := by
  have eq (x : V) : (mass H f x)^2 = ∑ p : H, mass H (diff f p.val) x := by
    unfold mass
    rw [← ac_sum]
    exact sum_congr rfl fun p _ => ac_onCoset f x p
  simp_rw [eq]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun p _ => mass_total size _

theorem dbl (v : V) : v + v = 0 := by
  funext i
  exact (by decide : ∀ b : ZMod 2, b+b=0) (v i)

theorem dblH (v : H) : v + v = 0 := Subtype.ext (dbl v.val)

open scoped Classical in
theorem neq_sum {x y : V} (e : x ≠ y) : x + y ≠ 0 :=
  fun a => e (add_right_cancel (a.trans (dbl y).symm))

open scoped Classical in
theorem upper_ac {f : V → ℤ} (s : IsSign f) (p : V) : ac f p ≤ 512 := by
  have t := (s.diff_sign p).total
  have b := card_filter_le (s := univ) (fun x => diff f p x = 1)
  rw [card_univ,card] at b
  rw [card] at t
  unfold ac
  unfold plus at t
  omega

open scoped Classical in
/-- Sign and correlation hypotheses for a marked direction in a subgroup of order 32. -/
structure Mark (g : V → ℤ) (H : AddSubgroup V) (u : H) : Prop where
  pm : IsSign g
  cubic : ∀ v, IsQuad (diff g v)
  total : ∑ x, g x = -184
  cap : ∀ v : V, v ≠ 0 → ac g v ≤ 128
  size : Fintype.card H = 32
  ne : u ≠ 0
  bias : ac g u.val = 128
  per : ∀ p : H, Commuting g u.val p.val

namespace Mark
variable {g : V → ℤ} {u : H} (s : Mark g H u)
include s

open scoped Classical in
theorem energy {p : H} (nz : p ≠ 0) (nu : p ≠ u) :
    ∑ x, (mass H (diff g p.val) x)^2 ≤ 65536 := by
  have off (r : H) (nr : r ≠ 0) (ru : r ≠ u) (rp : r ≠ p) (rpu : r ≠ p+u) :
      ac (diff g p.val) r.val ≤ 0 := by
    by_contra! pos
    have d := pos_period (s.pm.diff_sign p.val) (s.cubic p.val) pos
    have i : Independent u.val p.val r.val := by
      refine ⟨fun e => s.ne (Subtype.ext e),fun e => nz (Subtype.ext e),
        neq_sum (fun e => nu (Subtype.ext e)),fun e => nr (Subtype.ext e),
        neq_sum (fun e => ru (Subtype.ext e)),neq_sum (fun e => rp (Subtype.ext e)),?_⟩
      rw [add_assoc]
      exact neq_sum (fun e => rpu (Subtype.ext e))
    obtain ⟨v,nv,hv⟩ := large_of_flat s.pm s.total i (s.per p) (s.per r) d
    exact not_lt.mpr (s.cap v nv) hv
  have row (r : H) : ac (diff g p.val) r.val ≤
      (if r=0 then 512 else 0) + (if r=u then 512 else 0) +
      (if r=p then 512 else 0) + (if r=p+u then 512 else 0) := by
    have b := upper_ac (s.pm.diff_sign p.val) r.val
    split_ifs <;> first
      | omega
      | exact off r (by assumption) (by assumption) (by assumption) (by assumption)
  have e := sum_le_sum (s := univ) fun r _ => row r
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at e
  rw [mass_square s.size]
  omega

theorem shift (x : V) (h : H) :
    onCoset H g x (h+u) = onCoset H g x h * diff g u.val x := by
  simp only [onCoset,AddSubgroup.coe_add,← add_assoc]
  rw [← s.per h x,diff,← mul_assoc]
  rcases s.pm (x+h.val) with v|v <;> simp [v]

open scoped Classical in
theorem vanish (x : V) (neg : diff g u.val x = -1) : mass H g x = 0 := by
  have t : ∑ h : H, onCoset H g x (h+u) = ∑ h : H, onCoset H g x h :=
    Equiv.sum_comp (Equiv.addRight u) _
  simp only [s.shift,neg,mul_neg_one,sum_neg_distrib] at t
  unfold mass
  omega

open scoped Classical in
theorem lower (x : V) (p : H) : -32 - 2 * mass H g x ≤ mass H (diff g p.val) x := by
  rw [← ac_onCoset]
  exact corr_lower (fun i => s.pm _) s.size _

end Mark
end LeanPool.BinaryThreeWeight.Unrestricted.Flats
