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
import all LeanPool.ShortBinaryCodes.Universal
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Character sums over subsets of at most four coordinates.
The length-19 and length-32 applications both allow arbitrary columns. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Short19
open Finset
noncomputable section

variable {n : ℕ}

open scoped Classical in
/-- Sum the parity signs over the subsets of the chosen size. -/
private def coeff (s : Finset (Fin n)) (w : Fin n → ZMod 2) (k : ℕ) : ℤ :=
  ∑ T ∈ s.powersetCard k, sign (∑ i ∈ T, w i)

open scoped Classical in
private theorem zero_coeff (s : Finset (Fin n)) (w : Fin n → ZMod 2) :
    coeff s w 0 = 1 := by
  simp [coeff,sign]

open scoped Classical in
private theorem insertion {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s)
    (w : Fin n → ZMod 2) (k : ℕ) :
    coeff (insert i s) w (k+1) = coeff s w (k+1) + sign (w i) * coeff s w k := by
  have out {T : Finset (Fin n)} {a : ℕ} (h : T ∈ s.powersetCard a) : i ∉ T :=
    fun hmem => hi ((mem_powersetCard.mp h).1 hmem)
  have dis : Disjoint (s.powersetCard (k+1)) ((s.powersetCard k).image (insert i)) := by
    apply disjoint_left.mpr
    intro T h h'
    obtain ⟨U,_,rfl⟩ := mem_image.mp h'
    exact out h (mem_insert_self i U)
  have inj : Set.InjOn (insert i) (↑(s.powersetCard k) : Set (Finset (Fin n))) := by
    intro A hA B hB he
    have h := congrArg (fun T : Finset (Fin n) => T.erase i) he
    simpa only [erase_insert (out hA),erase_insert (out hB)] using h
  unfold coeff
  rw [powersetCard_succ_insert hi, sum_union dis, sum_image inj, mul_sum]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro T hT
  rw [sum_insert (out hT), sign_add]

open scoped Classical in
private theorem expand (s : Finset (Fin n)) (w : Fin n → ZMod 2) :
    let m : ℤ := s.card
    let z := ∑ i ∈ s, sign (w i)
    coeff s w 1 = z ∧
    2 * coeff s w 2 = z^2 - m ∧
    6 * coeff s w 3 = z^3 - (3*m-2)*z ∧
    24 * coeff s w 4 = z^4 - (6*m-8)*z^2 + 3*m*(m-2) := by
  induction s using Finset.induction_on with
  | empty =>
    have he (i : ℕ) (h : 0 < i) : powersetCard i (∅ : Finset (Fin n)) = ∅ :=
      powersetCard_eq_empty.mpr (by simpa using h)
    simp [coeff,he 1 (by decide),he 2 (by decide),he 3 (by decide),he 4 (by decide)]
  | @insert i s hi ih =>
    obtain ⟨a,b,c,d⟩ := ih
    simp only [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, sum_insert hi]
    rw [insertion hi w 0, insertion hi w 1, insertion hi w 2, insertion hi w 3, zero_coeff]
    rcases (show sign (w i) = 1 ∨ sign (w i) = -1 by unfold sign; split <;> simp) with h|h
    · rw [h]
      refine ⟨?_,?_,?_,?_⟩
      · linear_combination a
      · linear_combination b + 2*a
      · linear_combination c + 3*b
      · linear_combination d + 4*c
    · rw [h]
      refine ⟨?_,?_,?_,?_⟩
      · linear_combination a
      · linear_combination b - 2*a
      · linear_combination c - 3*b
      · linear_combination d - 4*c

open scoped Classical in
private theorem positive (C : Space n) [Fintype C] (k : ℕ) :
    0 ≤ ∑ x : C, coeff univ x.val k := by
  unfold coeff
  rw [sum_comm]
  apply sum_nonneg
  intro T _
  let f : C →+ ZMod 2 :=
    { toFun := fun x => ∑ i ∈ T, x.val i
      map_zero' := by simp
      map_add' := fun x y => by simp [sum_add_distrib] }
  change 0 ≤ ∑ x : C, sign (f x)
  rw [orthogonal]
  split <;> simp

open scoped Classical in
private theorem expansion (C : Space n) (x : C) :
    let m : ℤ := n
    let z := (n:ℤ) - 2 * wt x.val
    coeff univ x.val 1 = z ∧
    2 * coeff univ x.val 2 = z^2 - m ∧
    6 * coeff univ x.val 3 = z^3 - (3*m-2)*z ∧
    24 * coeff univ x.val 4 = z^4 - (6*m-8)*z^2 + 3*m*(m-2) := by
  have h := expand univ x.val
  have eq : (∑ i, sign (x.val i)) = (n:ℤ) - 2 * wt x.val := F_eq C x
  simpa only [card_univ,Fintype.card_fin,eq] using h

open scoped Classical in
/-- Linear combination of the constant term and coefficients of orders one, three and four. -/
private def lp (w : Fin 19 → ZMod 2) : ℤ :=
  8 + 13 * coeff univ w 1 + 4 * coeff univ w 3 + coeff univ w 4

/-- Quartic test polynomial in the signed weight at length 19. -/
private def test19 (t : ℕ) : ℤ :=
  let z := (19:ℤ) - 2*t
  192 + 312*z + 16*(z^3-55*z) + (z^4-106*z^2+969)

private theorem lp_eq (C : Space 19) (x : C) : 24 * lp x.val = test19 (wt x.val) := by
  obtain ⟨a,_,c,d⟩ := expansion C x
  unfold lp test19
  norm_num only [Nat.cast_ofNat] at a c d
  linear_combination 312*a + 16*c + d

open scoped Classical in
private theorem lp_sum (C : Space 19) [Fintype C] :
    8 * (Fintype.card C : ℤ) ≤ ∑ x : C, lp x.val := by
  simp only [lp,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ]
  linarith only [positive C 1, positive C 3, positive C 4]

open scoped Classical in
/-- The polynomial 8 + 13 K₁ + 4 K₃ + K₄ has positive aggregate
and is nonpositive at every allowed nonzero weight other than ten. -/
theorem weight_ten (C : Space 19) (hc : ∀ x : C, 2 ∣ wt x.val)
    (hm : ∀ x : C, x ≠ 0 → 6 ≤ wt x.val) (hk : Module.finrank (ZMod 2) C = 10) :
    ∃ x : C, wt x.val = 10 := by
  let : Fintype C := Fintype.ofFinite C
  have N : Fintype.card C = 1024 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), hk,ZMod.card]
    decide
  by_contra! missing
  have row (x : C) : lp x.val ≤ if x = 0 then 8007 else 0 := by
    have e := lp_eq C x
    split
    next hx =>
      subst x
      have z : wt (0:C).val = 0 := by simp [wt]
      rw [z,show test19 0 = 24*8007 by decide] at e
      omega
    next hx =>
      have small : wt x.val < 20 := Nat.lt_succ_of_le <| by
        simpa only [wt,card_univ,Fintype.card_fin] using
          card_filter_le (univ : Finset (Fin 19)) (fun j => x.val j ≠ 0)
      have good : ∀ i : Fin 20, 2 ∣ i.val → 6 ≤ i.val → i.val ≠ 10 → test19 i.val ≤ 0 :=
        by decide +kernel
      have h := good ⟨_,small⟩ (hc x) (hm x hx) (missing x)
      change test19 (wt x.val) ≤ 0 at h
      omega
  have low := lp_sum C
  rw [N] at low
  have high := sum_le_sum (s := univ) (fun x _ => row x)
  simp only [sum_ite_eq',mem_univ,ite_true] at high
  omega

open scoped Classical in
/-- The aggregate central polynomial needs no restriction on the columns. -/
theorem central (C : Space 32) [Fintype C] :
    (Fintype.card C : ℤ) * 960 ≤ ∑ x : C,
      let F := (32 : ℤ) - 2 * wt x.val
      F * (F+32) * (F^2-64) := by
  have row (x : C) :
      let z := (32:ℤ) - 2 * wt x.val
      z * (z+32) * (z^2-64) = 960 + 960 * coeff univ x.val 1 +
        240 * coeff univ x.val 2 + 192 * coeff univ x.val 3 + 24 * coeff univ x.val 4 := by
    obtain ⟨a,b,c,d⟩ := expansion C x
    norm_num only [Nat.cast_ofNat] at a b c d
    linear_combination -960*a -120*b -32*c - d
  simp only [row, sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ]
  linarith only [positive C 1, positive C 2, positive C 3, positive C 4]

end
end LeanPool.ShortBinaryCodes.General.Short19
