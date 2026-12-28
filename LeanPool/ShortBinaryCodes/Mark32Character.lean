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

public import LeanPool.ShortBinaryCodes.Mark32Kinds
import all LeanPool.ShortBinaryCodes.Universal
import all LeanPool.ShortBinaryCodes.Distribution32

/-! An independent signed-moment calculation for any nonzero extension
functional. It avoids tabulating all words of the twenty models. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Bisect32
open Finset Sharp32 Sharp32.Orbit32 Sep32 Pin32
noncomputable section

/-- A binary linear functional on the code. -/
abbrev Form (D : Space 32) := D →ₗ[B] B

variable {D : Space 32}

/-- The functional is a coordinate projection on the code. -/
def Single (f : Form D) : Prop := ∃ i, f = coordinate D i
/-- The functional is the sum of projections at two distinct positions. -/
def Double (f : Form D) : Prop := ∃ i j, i < j ∧ f = coordinate D i + coordinate D j

open scoped Classical in
theorem double_of_single (hz : ∀ x : D, x.val 0 = 0) {f : Form D}
    (hf : f ≠ 0) (s : Single f) : Double f := by
  obtain ⟨j,rfl⟩ := s
  have zero : coordinate D 0 = 0 := LinearMap.ext hz
  have ne : j ≠ 0 := fun h => hf (h ▸ zero)
  exact ⟨0,j,by omega, by rw [zero,zero_add]⟩

open scoped Classical in
theorem pair_unique (p : PairSumsDistinct D) (f : Form D) {a b : Fin 32}
    (lt : a < b) (h : f = coordinate D a + coordinate D b) (i j : Fin 32) :
    f = coordinate D i + coordinate D j → i ≠ j →
      (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  intro h' ne
  rcases lt_or_gt_of_ne ne with r|r
  · exact .inl (p i j a b r lt (fun x => DFunLike.congr_fun (h'.symm.trans h) x))
  · have t := p j i a b r lt (fun x =>
      DFunLike.congr_fun (((add_comm _ _).trans h'.symm).trans h) x)
    exact .inr ⟨t.2,t.1⟩

theorem bit_eq (f g : Form D) : (∀ x, f x + g x = 0) ↔ f = g := by
  have bit : ∀ u v : B, u + v = 0 ↔ u = v := by decide +kernel
  simp only [bit]
  exact ⟨LinearMap.ext,by rintro rfl _; rfl⟩

open scoped Classical in
private theorem delta [Fintype D] (f g : Form D) :
    ∑ x, sign (f x) * sign (g x) =
      if f = g then (Fintype.card D : ℤ) else 0 := by
  have h := orthogonal (f.toAddMonoidHom + g.toAddMonoidHom)
  simpa only [AddMonoidHom.add_apply,LinearMap.toAddMonoidHom_coe,sign_add,bit_eq] using h

open scoped Classical in
private theorem twisted_sum [Fintype D] (h : Allowed D) (k : Module.finrank B D = 10)
    (f : Form D) :
    ∑ x, sign (f x) * F D x =
      if Single f then (Fintype.card D : ℤ) else 0 := by
  have inj : Function.Injective (coordinate D) := by
    intro i j eq
    exact Sharp32.separate D ((length32_pair_criterion D h).mp k) i j
      (fun x => DFunLike.congr_fun eq x)
  have term (i : Fin 32) : ∑ x, sign (f x) * sign (x.val i) =
      if f = coordinate D i then (Fintype.card D : ℤ) else 0 :=
    delta f (coordinate D i)
  simp only [F,mul_sum]
  rw [sum_comm]
  simp only [term]
  by_cases g : Single f
  · rw [ite_eq_left g]
    obtain ⟨j,hj⟩ := g
    simp [hj,inj.eq_iff]
  · have ne (j : Fin 32) : f ≠ coordinate D j := fun e => g ⟨j,e⟩
    simp [ne,g]

open scoped Classical in
private theorem unequal {f : Form D} (hf : f ≠ 0) (i j : Fin 32)
    (h : f = coordinate D i + coordinate D j) : i ≠ j := by
  rintro rfl
  apply hf
  rw [h]
  ext x
  exact (by decide +kernel : ∀ t : B, t + t = 0) (x.val i)

open scoped Classical in
private theorem pair_sum (p : PairSumsDistinct D) (f : Form D) (hf : f ≠ 0) (q : ℤ) :
    (∑ i, ∑ j, if f = coordinate D i + coordinate D j then q else 0) =
      if Double f then 2 * q else 0 := by
  by_cases g : Double f
  · rw [ite_eq_left g]
    obtain ⟨a,b,lt,h⟩ := g
    have term (i j : Fin 32) :
        (if f = coordinate D i + coordinate D j then q else 0) =
          (if i = a ∧ j = b then q else 0) + (if i = b ∧ j = a then q else 0) := by
      by_cases u : f = coordinate D i + coordinate D j
      · rw [ite_eq_left u]
        rcases pair_unique p f lt h i j u (unequal hf i j u) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
          simp [lt.ne,lt.ne']
      · have not1 : ¬ (i=a ∧ j=b) := by rintro ⟨rfl,rfl⟩; contradiction
        have not2 : ¬ (i=b ∧ j=a) := by
          rintro ⟨rfl,rfl⟩
          exact u (h.trans (add_comm _ _))
        simp only [ite_eq_right u,ite_eq_right not1,ite_eq_right not2,add_zero]
    simp_rw [term,sum_add_distrib]
    simp [ite_and,Finset.sum_ite_irrel,two_mul]
  · have all (i j : Fin 32) : f ≠ coordinate D i + coordinate D j := by
      intro h
      rcases lt_or_gt_of_ne (unequal hf i j h) with l|l
      · exact g ⟨i,j,l,h⟩
      · exact g ⟨j,i,l,h.trans (add_comm _ _)⟩
    simp [g,all]

open scoped Classical in
private theorem twisted_square [Fintype D] (p : PairSumsDistinct D) (f : Form D) (hf : f ≠ 0) :
    ∑ x, sign (f x) * F D x ^ 2 =
      if Double f then 2 * (Fintype.card D : ℤ) else 0 := by
  rw [← pair_sum p f hf]
  simp only [F,sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← delta f (coordinate D i + coordinate D j)]
  apply sum_congr rfl
  intro x _
  rw [LinearMap.add_apply,sign_add,mul_comm (sign (x.val j))]
  rfl

open scoped Classical in
/-- Signed count at weight t, positive for zero values and negative for one values. -/
def bias (f : Form D) (t : ℕ) : ℤ :=
  letI : Fintype D := Fintype.ofFinite D
  ∑ x : D, if wt x.val = t then (if f x = 0 then 1 else -1) else 0

open scoped Classical in
/-- The three signed weight slices are determined by one- and two-column
incidences. No hypothesis on the location of a zero column is needed. -/
theorem slices (h : Allowed D) (k : Module.finrank B D = 10) (f : Form D) (hf : f ≠ 0) :
    bias f 12 + bias f 16 + bias f 20 = -1 ∧
    8 * (bias f 12 - bias f 20) + 32 = (if Single f then 1024 else 0) ∧
    64 * (bias f 12 + bias f 20) + 1024 = (if Double f then 2048 else 0) := by
  let : Fintype D := Fintype.ofFinite D
  have N : Fintype.card D = 1024 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), k, ZMod.card]
    decide
  have no : ¬ ∀ x, f x = 0 := fun a => hf (LinearMap.ext a)
  have zero : ∑ x, sign (f x) = 0 := by
    exact (orthogonal f.toAddMonoidHom).trans (ite_eq_right no)
  have one := twisted_sum h k f
  have two := twisted_square ((length32_pair_criterion _ h).mp k) f hf
  let g (t : ℕ) (x : D) : ℤ := if wt x.val = t then sign (f x) else 0
  have gc (t : ℕ) : (∑ x : D, g t x) = bias f t := rfl
  have total (x : D) :
      sign (f x) = g 12 x + g 16 x + g 20 x + (if x = 0 then 1 else 0) := by
    by_cases a : x = 0
    · subst x; simp [g, wt,sign]
    rcases h x a with b|b|b <;> norm_num [g,a,b]
  have fst (x : D) : sign (f x) * F D x =
      8 * (g 12 x - g 20 x) + (if x = 0 then 32 else 0) := by
    rw [F_eq]
    by_cases a : x = 0
    · subst x; simp [g, wt,sign]
    rcases h x a with b|b|b <;> norm_num [g,a,b] <;> ring
  have snd (x : D) : sign (f x) * F D x ^ 2 =
      64 * (g 12 x + g 20 x) + (if x = 0 then 1024 else 0) := by
    rw [F_eq]
    by_cases a : x = 0
    · subst x; simp [g, wt,sign]
    rcases h x a with b|b|b <;> norm_num [g,a,b] <;> ring
  simp only [total,sum_add_distrib,gc] at zero
  simp only [fst,sum_add_distrib,← mul_sum,sum_sub_distrib,gc] at one
  simp only [snd,sum_add_distrib,← mul_sum,gc] at two
  simp at zero
  norm_num [N] at one two
  exact ⟨by omega, one, two⟩

end
end LeanPool.ShortBinaryCodes.General.Bisect32
