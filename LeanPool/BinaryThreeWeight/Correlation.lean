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

public import LeanPool.BinaryThreeWeight.Quadratic
import all LeanPool.BinaryThreeWeight.Reduction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Autocorrelations of cubic signs on a binary space of size 256. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Bias
open Finset

variable {G : Type*} [AddCommGroup G]

/-- The product of `g` at `x` and at its translate by `u`. -/
def diff (g : G → ℤ) (u x : G) := g x * g (x+u)
/-- Every value of the function is either one or negative one. -/
def IsSign (g : G → ℤ) := ∀ x, g x = 1 ∨ g x = -1

/-- Every derivative is a character times a constant. -/
def IsQuad (g : G → ℤ) : Prop :=
  ∀ u, ∃ χ : G → ℤ, IsSign χ ∧ (∀ x y, χ (x+y) = χ x * χ y) ∧
    ∀ x, diff g u x = diff g u 0 * χ x

theorem IsSign.diff_sign {g : G → ℤ} (s : IsSign g) (u : G) : IsSign (diff g u) := by
  intro x
  rcases s x with h|h <;> rcases s (x+u) with k|k <;> simp [diff,h,k]

theorem IsQuad.restrict {g : G → ℤ} (h : IsQuad g) (H : AddSubgroup G) :
    IsQuad (fun x : H => g x.val) := by
  intro u
  obtain ⟨χ,s,add,e⟩ := h u.val
  exact ⟨fun x => χ x.val, fun x => s _, fun _ _ => add _ _, fun x => e x.val⟩

open scoped Classical in
private theorem half {n m : ℤ} (dvd : 2 * m ∣ n ^ 2) : 2 ∣ n := by
  have d := dvd_trans (dvd_mul_right (2 : ℤ) m) dvd
  rw [Int.dvd_iff_emod_eq_zero, sq, Int.mul_emod] at d
  by_contra h
  rw [show n % 2 = 1 by omega] at d
  contradiction

open scoped Classical in
theorem sq_step {n m : ℤ} (dvd : 4 * m ∣ n ^ 2) : ∃ k : ℤ, n = 2*k ∧ m ∣ k^2 := by
  obtain ⟨k,rfl⟩ := half (m := 2*m) (n := n) (by rw [← mul_assoc]; exact dvd)
  rw [mul_pow] at dvd
  exact ⟨k,rfl, Int.dvd_of_mul_dvd_mul_left (by decide : (4 : ℤ) ≠ 0) dvd⟩

theorem root32 {n : ℤ} (dvd : 512 ∣ n ^ 2) : 32 ∣ n := by
  obtain ⟨a,ha,da⟩ := sq_step (m := 128) dvd
  obtain ⟨b,hb,db⟩ := sq_step (m := 32) da
  obtain ⟨c,hc,dc⟩ := sq_step (m := 8) db
  obtain ⟨d,hd,dd⟩ := sq_step (m := 2) dc
  have := half (m := 1) dd
  omega

theorem root8 {n : ℤ} (dvd : 32 ∣ n ^ 2) : 8 ∣ n := by
  obtain ⟨a,ha,da⟩ := sq_step (m := 8) dvd
  obtain ⟨b,hb,db⟩ := sq_step (m := 2) da
  have := half (m := 1) db
  omega

variable [Fintype G]

open scoped Classical in
/-- The autocorrelation sum of `g` at displacement `u`. -/
def ac (g : G → ℤ) (u : G) : ℤ := ∑ x, diff g u x

open scoped Classical in
theorem ac_sum (g : G → ℤ) : ∑ u, ac g u = (∑ x, g x)^2 := by
  have shift (x : G) : ∑ u, g (x+u) = ∑ u, g u := Equiv.sum_comp (Equiv.addLeft x) g
  unfold ac diff
  rw [sum_comm, sq]
  simp only [← mul_sum, shift, ← sum_mul]

open scoped Classical in
theorem IsSign.ac_at_zero {g : G → ℤ} (sign : IsSign g) :
    ac g 0 = Fintype.card G := by
  have one (x : G) : diff g 0 x = 1 := by
    rcases sign x with value | value <;> simp [diff, value]
  simp [ac, one]

open scoped Classical in
/-- Bound autocorrelation below using only the sum of the sign function. -/
theorem IsSign.ac_lower {g : G → ℤ} (sign : IsSign g) (u : G) :
    -(Fintype.card G : ℤ) - 2 * (∑ x, g x) ≤ ac g u := by
  have pointwise (x : G) : -1 - g x - g (x + u) ≤ diff g u x := by
    rcases sign x with first | first <;> rcases sign (x + u) with second | second <;>
      rw [diff, first, second] <;> decide
  have bound := sum_le_sum (s := univ) fun x _ => pointwise x
  have shift : ∑ x, g (x + u) = ∑ x, g x := Equiv.sum_comp (Equiv.addRight u) _
  rw [sum_sub_distrib, sum_sub_distrib, shift, sum_const, card_univ, nsmul_eq_mul] at bound
  unfold ac
  omega

open scoped Classical in
theorem IsQuad.ac_dvd {g : G → ℤ} (h : IsQuad g) (u : G) :
    (Fintype.card G : ℤ) ∣ ac g u := by
  obtain ⟨χ,s,add,e⟩ := h u
  unfold ac
  conv_rhs => arg 2; ext x; rw [e x]
  rw [← mul_sum]
  rcases char_sum χ s add with r|r
  · rw [r]; exact dvd_mul_left _ _
  rw [r, mul_zero]; exact dvd_zero _

open scoped Classical in
theorem IsQuad.square_dvd {g : G → ℤ} (h : IsQuad g) :
    (Fintype.card G : ℤ) ∣ (∑ x, g x)^2 := by
  rw [← ac_sum]
  exact dvd_sum fun u _ => h.ac_dvd u

open scoped Classical in
/-- A nonconstant quadratic sign has at most three quarters positive values. -/
theorem IsQuad.small {g : G → ℤ} (h : IsQuad g) (s : IsSign g) (u : G) (hu : g u ≠ g 0) :
    2 * ∑ x, g x ≤ (Fintype.card G : ℤ) := by
  obtain ⟨χ,t,add,e⟩ := h u
  have neg : diff g u 0 = -1 := by
    unfold diff; rw [zero_add]
    rcases s 0 with a|a <;> rcases s u with b|b <;> rw [a,b] <;> omega
  have step (x : G) : g x + g (x+u) ≤ 1 - χ x := by
    have r := e x
    rw [neg, diff] at r
    rcases s x with a|a <;> rcases s (x+u) with b|b <;> rw [a,b] at r ⊢ <;> omega
  have b := sum_le_sum (s := univ) fun x _ => step x
  have shift : ∑ x, g (x+u) = ∑ x, g x := Equiv.sum_comp (Equiv.addRight u) _
  rw [sum_add_distrib, sum_sub_distrib, shift, sum_const, card_univ, nsmul_eq_mul, mul_one] at b
  rcases char_sum χ t add with a|a <;> omega

open scoped Classical in
/-- An aperiodic displacement cannot have the constant positive derivative. -/
theorem IsQuad.ac_le_of_aperiodic {g : G → ℤ} {u : G} (quad : IsQuad (diff g u))
    (sign : IsSign g) (aperiodic : ¬∀ x, g (x + u) = g x) :
    2 * ac g u ≤ Fintype.card G := by
  by_cases same : ∀ x, diff g u x = diff g u 0
  · rcases sign.diff_sign u 0 with one | negative
    · exfalso
      apply aperiodic
      intro x
      have product := (same x).trans one
      rcases sign x with value | value <;> rw [diff, value] at product <;> omega
    · unfold ac
      simp_rw [same, negative]
      rw [sum_const, card_univ, nsmul_eq_mul]
      omega
  · obtain ⟨x, difference⟩ := not_forall.mp same
    exact quad.small (sign.diff_sign u) x difference

open scoped Classical in
/-- Pairing along a nonzero involutory period doubles the autocorrelation divisor. -/
theorem periodic_square_dvd_of_ac {g : G → ℤ} {divisor : ℤ} (dvd : ∀ v, divisor ∣ ac g v)
    (u : G) (ne : u ≠ 0) (twiceU : u + u = 0) (per : ∀ x, g (x + u) = g x) :
    2 * divisor ∣ (∑ x, g x) ^ 2 := by
  let e := Fintype.equivFin G
  let f (x : G) := if e x < e (x+u) then ac g x else 0
  have pair (x : G) : ac g x = f x + f (x+u) := by
    have inv : ac g (x+u) = ac g x := by simp only [ac,diff,← add_assoc,per]
    have lt : e x ≠ e (x+u) := e.injective.ne (by simpa using ne)
    simp only [f,inv,add_assoc,twiceU,add_zero]
    rcases lt_or_gt_of_ne lt with l|l <;> simp [l, not_lt.mpr l.le]
  have d : divisor ∣ ∑ x, f x := by
    apply dvd_sum
    intro x _
    unfold f
    split
    · exact dvd x
    exact dvd_zero _
  have perm : ∑ x, f (x+u) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight u) _
  rw [← ac_sum]
  simp_rw [pair]
  rw [sum_add_distrib, perm, ← two_mul]
  exact mul_dvd_mul (dvd_refl _) d

open scoped Classical in
/-- The extra factor two comes from a nonzero period of the derivative. -/
theorem IsQuad.periodic_square {g : G → ℤ} (h : IsQuad g)
    (u : G) (ne : u ≠ 0) (twiceU : u + u = 0) (per : ∀ x, g (x + u) = g x) :
    2 * (Fintype.card G : ℤ) ∣ (∑ x, g x)^2 :=
  periodic_square_dvd_of_ac h.ac_dvd u ne twiceU per

/-- Translation periods of a function. -/
def periods (g : G → ℤ) : AddSubgroup G where
  carrier := {u | ∀ x, g (x+u) = g x}
  zero_mem' x := by simp
  add_mem' {u v} hu hv x := by rw [← add_assoc,hv,hu]
  neg_mem' {u} hu x := by simpa using (hu (x + -u)).symm

open scoped Classical in
theorem inv_div (H : AddSubgroup G) [Fintype H] (f : G → ℤ)
    (inv : ∀ x, ∀ d : H, f (x + d.val) = f x) :
    (Fintype.card H : ℤ) ∣ ∑ x, f x := by
  let repr (x : G) := (x : G ⧸ H).out
  let k (x : G) := if x = repr x then f x else 0
  have split (x : G) : f x = ∑ d : H, k (x+d.val) := by
    have mem : repr x - x ∈ H := QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq _)
    let r : H := ⟨_,mem⟩
    have h (d : H) : x+d.val = repr (x+d.val) ↔ d = r := by
      have eq : repr (x+d.val) = repr x := by
        unfold repr
        rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).mpr d.property,add_zero]
      rw [eq, add_comm, ← eq_sub_iff_add_eq]
      exact ⟨fun t => Subtype.ext t, fun t => congrArg Subtype.val t⟩
    simp [k, h, inv]
  refine ⟨∑ x, k x, ?_⟩
  simp_rw [split]
  rw [sum_comm]
  have shift (d : H) : ∑ x, k (x+d.val) = ∑ x, k x := Equiv.sum_comp (Equiv.addRight d.val) _
  simp [shift]

open scoped Classical in
/-- The number of arguments on which `g` takes the value one. -/
def plus (g : G → ℤ) : ℤ := (univ.filter fun x => g x = 1).card

omit [AddCommGroup G] in
open scoped Classical in
theorem IsSign.total {g : G → ℤ} (s : IsSign g) :
    ∑ x, g x = 2 * plus g - (Fintype.card G : ℤ) := by
  have r (x : G) : g x = 2 * (if g x = 1 then 1 else 0) - 1 := by
    rcases s x with h|h <;> simp [h]
  conv_lhs => arg 2; ext x; rw [r x]
  rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rfl

/-- A normalized sign function with quadratic differences and the specified cyclic symmetry. -/
structure Cubic (g : G → ℤ) (r : Equiv.Perm G) : Prop where
  zero : g 0 = 1
  sign : IsSign g
  quad : ∀ u, IsQuad (diff g u)
  two : ∀ u : G, u+u = 0
  add : ∀ x y, r (x+y) = r x + r y
  cube : ∀ x, r (r (r x)) = x
  orbit : ∀ x, r (r x) = x+r x
  inv : ∀ x, g (r x) = g x

namespace Cubic
variable {g : G → ℤ} {r : Equiv.Perm G} (a : Cubic g r)
include a

open scoped Classical in
theorem ac_zero (u : G) (neg : g u = -1) : ac g u = 0 := by
  let h := diff (diff g u) (r u)
  have stable (x : G) : h (r x) = h x := by
    have e : g (r x + u) = g (x+(u+r u)) := by
      rw [← a.orbit, ← a.inv (x + r (r u)), a.add, a.cube]
    have f : g (r x + r u + u) = g (x+r u) := by
      rw [← a.inv (x+r u),a.add, a.orbit u, add_assoc, add_comm (r u) u]
    simp only [h, diff, e, f, a.inv]
    rw [← a.add, a.inv]
    rw [add_assoc x (r u) u, add_comm (r u) u]
    ring
  have hn : h 0 = -1 := by
    simp only [h, diff, zero_add, add_comm (r u) u, ← a.orbit, a.inv, a.zero, neg]
    decide
  obtain ⟨χ,s,add,e⟩ := a.quad u (r u)
  change ∀ x, h x = h 0 * χ x at e
  have fixed (x : G) : χ (r x) = χ x := by
    have t := stable x
    rw [e (r x),e x,hn] at t
    omega
  have step (x : G) : diff g u (x+r u) = -diff g u x := by
    have t := fixed (r x)
    rw [a.orbit,add,fixed] at t
    have b := e x
    rw [hn] at b
    change diff g u x * diff g u (x+r u) = _ at b
    rcases s x with l|l <;> rcases a.sign.diff_sign u x with m|m <;>
      simp only [l,m] at t b ⊢ <;> omega
  have t := Equiv.sum_comp (Equiv.addRight (r u)) (diff g u)
  change (∑ x, diff g u (x+r u)) = ∑ x, diff g u x at t
  simp only [step, sum_neg_distrib] at t
  unfold ac
  omega

open scoped Classical in
theorem mult (hc : Fintype.card G = 256) : 4 ∣ plus g ∧ 3 ∣ (256 - plus g) := by
  have d (u : G) : 32 ∣ ac g u := by
    by_cases hu : u = 0
    · subst u
      have sqr (x : G) : diff g 0 x = 1 := by
        rcases a.sign x with h|h <;> simp [diff, h]
      simp [ac,sqr,hc]
    have t := (a.quad u).periodic_square u hu (a.two u) (fun x => by
      simp only [diff,add_assoc,a.two,add_zero,mul_comm])
    rw [hc] at t
    exact root32 t
  have b := dvd_sum (s := univ) (fun u _ => d u)
  rw [ac_sum, a.sign.total, hc] at b
  have t := root8 b
  have l := three_dvd r a.cube (fun x => ¬g x = 1) (fun x => by rw [a.inv]) (by
    intro x hx he
    have k := a.orbit x
    rw [he,he,a.two] at k
    exact hx (k ▸ a.zero))
  have split := card_filter_add_card_filter_not (s := univ) (fun x => g x = 1)
  rw [card_univ,hc] at split
  unfold plus at *
  constructor <;> omega

open scoped Classical in
/-- In a negative direction the intersection of two translates of the
positive set has size exactly n - 64. -/
theorem intersection (hc : Fintype.card G = 256) (u : G) (neg : g u = -1) :
    64 ≤ plus g ∧ (plus g = 64 → ∀ x, g x = 1 → g (x+u) ≠ 1) := by
  let f (x : G) := 1 + g x + g (x+u) + diff g u x
  have nn (x : G) : 0 ≤ f x := by
    rcases a.sign x with h|h <;> rcases a.sign (x+u) with k|k <;>
      unfold f diff <;> rw [h,k] <;> decide
  have shift : ∑ x, g (x+u) = ∑ x, g x := Equiv.sum_comp (Equiv.addRight u) _
  have e : ∑ x, f x = 4 * (plus g - 64) := by
    unfold f
    have z : ∑ x, diff g u x = 0 := a.ac_zero u neg
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,shift,z,a.sign.total,sum_const,
      card_univ,nsmul_eq_mul,hc]
    ring
  have h := sum_nonneg (s := univ) fun x _ => nn x
  refine ⟨by omega, ?_⟩
  intro n x hx he
  have b := single_le_sum (f := f) (fun x _ => nn x) (mem_univ x)
  have fx : f x = 4 := by unfold f diff; rw [hx,he]; decide
  omega

open scoped Classical in
theorem bound (hc : Fintype.card G = 256) :
    (∑ x, g x)^2 ≤ 128 * (plus g + Fintype.card (periods g)) := by
  have term (u : G) : ac g u ≤ 128 *
      ((if g u = 1 then 1 else 0 : ℤ) + if u ∈ periods g then 1 else 0) := by
    rcases a.sign u with hu|hu
    · rw [ite_eq_left hu]
      by_cases hp : u ∈ periods g
      · have pt (x : G) : diff g u x = 1 := by
          have e : g (x+u) = g x := hp x
          rcases a.sign x with h|h <;> rw [diff,e,h] <;> decide
        simp [ac,pt,hc,hp]
      · rw [ite_eq_right hp]
        change ¬∀ x, g (x+u) = g x at hp
        obtain ⟨x,hx⟩ := Classical.not_forall.mp hp
        have ne : diff g u x ≠ diff g u 0 := by
          rw [diff,diff,zero_add,hu,a.zero]
          rcases a.sign x with h|h <;> rcases a.sign (x+u) with k|k <;> rw [h,k] <;> omega
        have b := (a.quad u).small (a.sign.diff_sign u) x ne
        rw [hc] at b
        unfold ac
        omega
    rw [a.ac_zero u hu]
    split_ifs <;> decide
  have t := sum_le_sum (s := univ) fun u _ => term u
  rw [ac_sum, ← mul_sum, sum_add_distrib, sum_boole, sum_boole] at t
  rw [Fintype.card_subtype (fun x => x ∈ periods g)]
  exact t

open scoped Classical in
theorem gap (hc : Fintype.card G = 256) (small : plus g ≤ 82) : plus g = 64 := by
  have low : 64 ≤ plus g := by
    by_cases h : ∀ x, g x = 1
    · simp [plus,h,hc]
    obtain ⟨u,hu⟩ := Classical.not_forall.mp h
    exact (a.intersection hc u ((a.sign u).resolve_left hu)).1
  obtain ⟨b,c⟩ := a.mult hc
  have n : plus g = 64 ∨ plus g = 76 := by omega
  rcases n with n|n
  · exact n
  have d := inv_div (periods g) (fun x => if g x = 1 then 1 else 0)
    (fun x u => by rw [show g (x+u.val) = g x from u.property x])
  rw [sum_boole] at d
  change (Fintype.card (periods g) : ℤ) ∣ plus g at d
  rw [n] at d
  have s := (periods g).card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,hc] at s
  have d' : Fintype.card (periods g) ∣ 76 := Int.natCast_dvd_natCast.mp d
  have k : Fintype.card (periods g) ∣ 4 := Nat.dvd_gcd s d'
  have t := Nat.le_of_dvd (by decide : 0 < 4) k
  have w := a.bound hc
  rw [a.sign.total,hc,n] at w
  omega

open scoped Classical in
/-- The extremal positive set is closed under addition. -/
def positiveGroup (hc : Fintype.card G = 256) (n : plus g = 64) : AddSubgroup G where
  carrier := {x | g x = 1}
  zero_mem' := a.zero
  add_mem' {x y} hx hy := by
    change g (x+y) = 1
    by_contra h
    have no := (a.intersection hc _ ((a.sign _).resolve_left h)).2 n x hx
    rw [← add_assoc,a.two,zero_add] at no
    exact no hy
  neg_mem' {x} hx := by
    have e : -x = x := neg_eq_of_add_eq_zero_right (a.two x)
    rw [e]; exact hx

end Cubic
end LeanPool.BinaryThreeWeight.Bias
