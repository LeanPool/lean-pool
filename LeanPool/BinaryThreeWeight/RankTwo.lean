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

public import LeanPool.BinaryThreeWeight.RankRoute
import all LeanPool.BinaryThreeWeight.Moments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! If a derivative has sum 256, the 128 negative positions must be
the radical itself. An affine translate disjoint from zero would force
two Walsh coefficients to be opposites. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted
open Finset Bias

private theorem two (x : V) : x+x = 0 := by
  funext i
  exact (by decide : ∀ b : ZMod 2, b+b=0) _

/-- The binary space with two coordinates. -/
abbrev PairSpace := Fin 2 → ZMod 2

open scoped Classical in
theorem quotient_pair (R : AddSubgroup V) (size : Fintype.card R = 128) :
    ∃ p : V →ₗ[ZMod 2] PairSpace, Function.Surjective p ∧ (∀ x, p x = 0 ↔ x ∈ R) := by
  let S : Submodule (ZMod 2) V := {
    carrier := R
    zero_mem' := R.zero_mem
    add_mem' := fun hx hy => R.add_mem hx hy
    smul_mem' := by
      intro a x hx
      rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) a with rfl|rfl
      · rw [zero_smul]; exact R.zero_mem
      rw [one_smul]; exact hx }
  let _ : Fintype (V ⧸ S) := Fintype.ofFinite _
  have d := R.card_eq_card_quotient_mul_card_addSubgroup
  change Nat.card V = Nat.card (V ⧸ S) * Nat.card R at d
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,card,size] at d
  have eq : Fintype.card (V ⧸ S) = 4 := by omega
  rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card] at eq
  have dim : Module.finrank (ZMod 2) (V ⧸ S) = 2 :=
    (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective eq
  let e : (V ⧸ S) ≃ₗ[ZMod 2] PairSpace := LinearEquiv.ofFinrankEq _ _ (by
    rw [dim,Module.finrank_fin_fun])
  refine ⟨e.toLinearMap.comp S.mkQ,e.surjective.comp S.mkQ_surjective,?_⟩
  intro x
  change e (S.mkQ x) = 0 ↔ _
  rw [map_eq_zero_iff e e.injective,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rfl

open scoped Classical in
/-- Translating the negative locus of a marked derivative by one of its points gives its radical. -/
theorem marked_negative_coset {g : V → ℤ} (pm : IsSign g) {u : V}
    (m : Marked g u 128) : ∃ w : V, ∀ x, diff g u (w + x) = -1 ↔ x ∈ rad (diff g u) := by
  let R := rad (diff g u)
  let N := univ.filter fun v => ¬diff g u v = 1
  have mem (v : V) : v ∈ N ↔ diff g u v = -1 := by
    simp only [N,mem_filter,mem_univ,true_and]
    rcases pm.diff_sign u v with h|h <;> omega
  have total : ∑ x, diff g u x = 256 := m.2.1
  have size : N.card = 128 := by
    have k := (pm.diff_sign u).total
    rw [total,card,plus] at k
    have e := card_filter_add_card_filter_not (s := univ) fun v => diff g u v = 1
    rw [card_univ,card] at e
    unfold N
    omega
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < N.card by omega)
  let f (r : R) := w + r.val
  have incl : univ.image f ⊆ N := by
    intro y hy
    obtain ⟨r,_,rfl⟩ := mem_image.mp hy
    obtain ⟨a,ha⟩ := r.property
    have t : ∑ v, diff g u (v+r.val) = ∑ v, diff g u v :=
      Equiv.sum_comp (Equiv.addRight r.val) _
    simp_rw [ha] at t
    rw [← sum_mul,total] at t
    apply (mem _).mpr
    rw [show f r = w+r.val from rfl,ha,show a = 1 by omega,mul_one]
    exact (mem _).mp hw
  have eq : univ.image f = N := by
    apply eq_of_subset_of_card_le incl
    rw [size,card_image_of_injective _ (show Function.Injective f from
      fun _ _ h => Subtype.ext (add_left_cancel h)),card_univ,show Fintype.card R = 128 from m.2.2]
  refine ⟨w,fun x => ?_⟩
  rw [← mem,← eq]
  constructor
  · intro h
    obtain ⟨r,_,hr⟩ := mem_image.mp h
    exact (add_left_cancel (show w + r.val = w + x from hr)) ▸ r.property
  intro h
  exact mem_image.mpr ⟨⟨x,h⟩,mem_univ _,rfl⟩

open scoped Classical in
/-- If the negative locus meets every frequency kernel, its coset is the radical itself. -/
theorem rank_two_radical_of_changes_span {g : V → ℤ} (pm : IsSign g) {u : V}
    (m : Marked g u 128) (changes : ∀ l : Frequency, ∃ x, diff g u x = -1 ∧ l x = 0)
    (x : V) : diff g u x = -1 ↔ x ∈ rad (diff g u) := by
  let R := rad (diff g u)
  obtain ⟨w,hw⟩ := marked_negative_coset pm m
  obtain ⟨p,_,ker⟩ := quotient_pair R m.2.2
  have translate (v : V) : diff g u v = -1 ↔ w + v ∈ R := by
    simpa only [← add_assoc,double,zero_add] using hw (w + v)
  have z : p w = 0 := by
    funext i
    obtain ⟨v,hv,t⟩ := changes ((LinearMap.proj i).comp p)
    change p v i = 0 at t
    have e := congrFun ((ker _).mpr ((translate v).mp hv)) i
    rw [map_add] at e
    simpa only [Pi.add_apply,Pi.zero_apply,t,add_zero] using e
  have wh : w ∈ R := (ker w).mp z
  rw [translate x]
  constructor
  · intro h
    simpa only [← add_assoc,double,zero_add] using R.add_mem wh h
  exact R.add_mem wh

namespace Spectrum
variable {g : V → ℤ} (s : Spectrum g)
include s

open scoped Classical in
theorem no_opposite (a b : Frequency) : transform g a + transform g b ≠ 0 := by
  obtain ⟨i,_,e⟩ := s.frequencies a
  obtain ⟨j,_,f⟩ := s.frequencies b
  omega

open scoped Classical in
theorem changes_span (u : V) (ne : u ≠ 0) (l : Frequency) :
    ∃ x, diff g u x = -1 ∧ l x = 0 := by
  by_contra! h
  obtain ⟨j,hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra! z
    exact ne (funext z)
  let a : Frequency := LinearMap.proj j
  have hu : a u = 1 := (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ hj
  have shift (x : V) : bitSign (a (x+u)) = -bitSign (a x) := by
    rw [map_add,hu]
    exact (by decide : ∀ b : ZMod 2, bitSign (b+1) = -bitSign b) _
  have neg (x : V) : diff g u x = -1 → l x = 1 := fun z =>
    (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ (h x z)
  have lu : l u = 0 := by
    obtain ⟨x,hx⟩ := Classical.not_forall.mp (s.aperiodic u ne)
    have a0 : diff g u x = -1 := by
      rcases s.pm x with f|f <;> rcases s.pm (x+u) with t|t <;>
        rw [diff,f,t] <;> omega
    have a1 : diff g u (x+u) = -1 := by
      rw [diff,add_assoc,two,add_zero,mul_comm]
      exact a0
    have e := neg _ a1
    rw [map_add,neg _ a0] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  let F (x : V) := g x * bitSign (a x) + g x * bitSign ((a+l) x)
  have anti (x : V) : F (x+u) = - F x := by
    have mul (v w : ZMod 2) : bitSign (v+w) = bitSign v * bitSign w := sign_add _ _
    simp only [F,LinearMap.add_apply,mul,shift,show l (x+u) = l x by rw [map_add,lu,add_zero]]
    by_cases t : g (x+u) = g x
    · rw [t]; ring
    have f : diff g u x = -1 := by
      rcases s.pm x with f|f <;> rcases s.pm (x+u) with r|r <;>
        rw [diff,f,r] <;> omega
    rw [neg _ f,show bitSign 1 = -1 by rfl]
    ring
  have t : ∑ x, F (x+u) = ∑ x, F x := Equiv.sum_comp (Equiv.addRight u) F
  simp only [anti,sum_neg_distrib] at t
  apply s.no_opposite a (a+l)
  rw [transform,transform,← sum_add_distrib]
  change ∑ x, F x = 0
  omega

open scoped Classical in
theorem rank_two_radical {u : V} (m : Marked g u 128) (x : V) :
    diff g u x = -1 ↔ x ∈ rad (diff g u) :=
  rank_two_radical_of_changes_span s.pm m (s.changes_span u m.1) x

theorem rank_two_negative {u : V} (m : Marked g u 128) : g u = -1 := by
  have t := (s.rank_two_radical m 0).mpr (AddSubgroup.zero_mem _)
  rwa [diff,s.zero,one_mul,zero_add] at t

end Spectrum
end LeanPool.BinaryThreeWeight.Unrestricted
