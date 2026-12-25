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

public import LeanPool.ShortBinaryCodes.Universal
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Reduction from arbitrary binary [31,10,≥12] codes to even ones.
At any chosen coordinate, replace the bit by the sum of the other thirty.
An original one can only lower the weight, and an original zero can only
raise it. Comparing the two images rules out each intervening odd weight. -/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Base31
open Finset

namespace Reset
/-- The binary words of length 31. -/
private abbrev V := Fin 31 → ZMod 2

open scoped Classical in
/-- Adding the original parity at i replaces that bit by the sum off i. -/
private def resetAt (i : Fin 31) : V →ₗ[ZMod 2] V where
  toFun w j := w j + if i = j then ∑ k, w k else 0
  map_add' u v := by
    funext j
    simp only [Pi.add_apply, sum_add_distrib]
    by_cases h : i = j <;> simp [h, add_add_add_comm]
  map_smul' a w := by
    funext j
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h : i = j <;> simp [h, mul_add, mul_sum]

open scoped Classical in
/-- Natural number indicator of a nonzero digit. -/
private def bit (a : ZMod 2) : ℕ := if a ≠ 0 then 1 else 0

open scoped Classical in
private theorem sum_bits (w : V) : ∑ i, bit (w i) = wt w := by
  simp only [bit, wt, card_filter]

open scoped Classical in
private theorem sum_cast (w : V) : ∑ i, w i = (wt w : ZMod 2) := by
  rw [← sum_bits, Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  exact (by decide : ∀ a : ZMod 2, a = (bit a : ZMod 2)) (w j)

open scoped Classical in
private theorem even (i : Fin 31) (w : V) : 2 ∣ wt (resetAt i w) := by
  rw [← ZMod.natCast_eq_zero_iff, ← sum_cast]
  change (∑ j, (w j + if i = j then ∑ k, w k else 0)) = 0
  rw [sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ i)]
  exact (by decide : ∀ a : ZMod 2, a + a = 0) _

open scoped Classical in
private theorem shift (i : Fin 31) (w : V) :
    wt w ≤ wt (resetAt i w) + 1 ∧ wt (resetAt i w) ≤ wt w + 1 ∧
    (w i ≠ 0 → wt (resetAt i w) ≤ wt w) ∧
    (w i = 0 → wt w ≤ wt (resetAt i w)) := by
  have row (j : Fin 31) :
      bit (resetAt i w j) + (if i = j then bit (w i) else 0) =
      bit (w j) + (if i = j then bit (resetAt i w i) else 0) := by
    by_cases e : i = j
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl, add_comm]
    · have h : resetAt i w j = w j := by
        change w j + (if i = j then ∑ k, w k else 0) = w j
        rw [ite_eq_right e, add_zero]
      rw [ite_eq_right e, ite_eq_right e, h]
  have h := sum_congr (s₁ := univ) rfl fun j _ => row j
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq, sum_ite_eq,
      ite_eq_left (mem_univ i), ite_eq_left (mem_univ i), sum_bits, sum_bits] at h
  have h1 := (by decide : ∀ a : ZMod 2, bit a ≤ 1) (w i)
  have h2 := (by decide : ∀ a : ZMod 2, bit a ≤ 1) (resetAt i w i)
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro hi
    rw [show bit (w i) = 1 by simp [bit,hi]] at h
    omega
  · intro hi
    rw [show bit (w i) = 0 by simp [bit,hi]] at h
    omega

open scoped Classical in
/-- The even image still has distance at least twelve, since shortening
the support by at most one can only lower the immediate bound to eleven. -/
private theorem image_distance (C : Space 31) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (i : Fin 31) (x : C) (hx : x ≠ 0) : 12 ≤ wt (resetAt i x.val) := by
  have a := hd x hx
  have b := (shift i x.val).1
  have e := even i x.val
  omega

open scoped Classical in
private theorem image_weights
    (he : ∀ C : Space 31, (∀ x : C, x ≠ 0 → 12 ≤ wt x.val) → (∀ x : C, 2 ∣ wt x.val) →
      Module.finrank (ZMod 2) C = 10 → ∀ x : C, x ≠ 0 →
      wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20)
    (C : Space 31) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 10) (x : C) (hx : x ≠ 0) (i : Fin 31) :
    wt (resetAt i x.val) = 12 ∨ wt (resetAt i x.val) = 16 ∨
    wt (resetAt i x.val) = 20 := by
  let f := (resetAt i).comp C.subtype
  have lo (y : C) (hy : y ≠ 0) : 12 ≤ wt (f y) := image_distance C hd i y hy
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro y hy
    by_contra h
    have hw := lo y h
    rw [hy] at hw
    simp [wt] at hw
  have hd' (z : f.range) (hz : z ≠ 0) : 12 ≤ wt z.val := by
    obtain ⟨y,rfl⟩ := f.surjective_rangeRestrict z
    exact lo y (fun h => hz (by rw [h,map_zero]))
  have even' (z : f.range) : 2 ∣ wt z.val := by
    obtain ⟨y,rfl⟩ := f.surjective_rangeRestrict z
    exact even i y.val
  have hk' := (LinearMap.finrank_range_of_inj inj).trans hk
  have hx' : f.rangeRestrict x ≠ 0 := by
    intro h
    exact hx ((f.injective_rangeRestrict_iff.mpr inj) (h.trans (map_zero _).symm))
  exact he f.range hd' even' hk' (f.rangeRestrict x) hx'

end Reset

open scoped Classical in
/-- It suffices to classify weights in the even case. -/
theorem reset31 :
    (∀ C : Space 31, (∀ x : C, x ≠ 0 → 12 ≤ wt x.val) → (∀ x : C, 2 ∣ wt x.val) →
      Module.finrank (ZMod 2) C = 10 → ∀ x : C, x ≠ 0 →
      wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20) →
    ∀ C : Space 31, (∀ x : C, x ≠ 0 → 12 ≤ wt x.val) →
      Module.finrank (ZMod 2) C = 10 → ∀ x : C, x ≠ 0 →
      wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20 := by
  intro he C hd hk x hx
  have images := Reset.image_weights he C hd hk x hx
  have one : ∃ i, x.val i ≠ 0 := by
    by_contra! h
    exact hx (Subtype.ext (funext h))
  obtain ⟨i,hi⟩ := one
  have wi := images i
  obtain ⟨i1,_,i2,_⟩ := Reset.shift i x.val
  have i3 := i2 hi
  by_cases zero : ∃ j, x.val j = 0
  · obtain ⟨j,hj⟩ := zero
    have wj := images j
    obtain ⟨_,j1,_,j2⟩ := Reset.shift j x.val
    have j3 := j2 hj
    omega
  · have all : ∀ j, x.val j ≠ 0 := not_exists.mp zero
    have full : wt x.val = 31 := by
      rw [wt, filter_true_of_mem (fun j _ => all j), card_univ, Fintype.card_fin]
    omega

end LeanPool.ShortBinaryCodes.General.Base31
