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

public import LeanPool.BinaryThreeWeight.Radical
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Local estimates for signs on groups of order 32. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Flats
open Finset Bias

variable {G : Type} [AddCommGroup G] [Fintype G] {f : G → ℤ}

open scoped Classical in
theorem corr_lower (s : IsSign f) (size : Fintype.card G = 32) (p : G) :
    -32 - 2 * ∑ x, f x ≤ ac f p := by
  have point (x : G) : -1 - f x - f (x+p) ≤ diff f p x := by
    rcases s x with a|a <;> rcases s (x+p) with b|b <;> rw [diff,a,b] <;> decide
  have le := sum_le_sum (s := univ) fun x _ => point x
  have sh : ∑ x, f (x+p) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight p) _
  rw [sum_sub_distrib,sum_sub_distrib,sh,sum_const,card_univ,size,nsmul_eq_mul] at le
  unfold ac
  omega

open scoped Classical in
theorem high_pair (s : IsSign f) (size : Fintype.card G = 32)
    (dbl : ∀ x : G, x + x = 0) {u : G} (hu : u ≠ 0) (per : ∀ x, f (x + u) = f x)
    (lo : -24 ≤ ∑ x, f x) (hi : ∑ x, f x < -16) :
    ∃ p : G, p ≠ 0 ∧ p ≠ u ∧ 16 < ac f p := by
  let P := univ.filter fun x => f x = 1
  have many : 4 ≤ P.card := by
    have e := s.total
    rw [size] at e
    change 4 ≤ (P.card : ℕ)
    change ∑ x, f x = 2 * (P.card : ℤ) - _ at e
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.card by omega)
  have ex : ∃ y ∈ P, y ≠ x ∧ y ≠ x+u := by
    by_contra! h
    have sub : P ⊆ {x,x+u} := by
      intro y hy
      by_cases e : y = x
      · simp [e]
      simp [h y hy e]
    have le := card_le_card sub
    have sm : ({x,x+u} : Finset G).card ≤ 2 := by
      exact (card_insert_le _ _).trans (by simp)
    omega
  obtain ⟨y,hy,ne,nu⟩ := ex
  let p := y-x
  have xp : x+p = y := by simp [p]
  have yp : y+p = x := by
    rw [← xp]
    rw [add_assoc,dbl,add_zero]
  have pn : p ≠ 0 := by intro e; rw [e,add_zero] at xp; exact ne xp.symm
  have pu : p ≠ u := by intro e; rw [e] at xp; exact nu xp.symm
  refine ⟨p,pn,pu,?_⟩
  let A : Finset G := {x,x+u,y,y+u}
  have cardA : A.card = 4 := by
    have t : x ≠ y+u := by
      intro e
      apply nu
      rw [e,add_assoc,dbl,add_zero]
    simp [A,hu,t,ne.symm,nu.symm]
  let q (z : G) := 1 + f z + f (z+p) + diff f p z
  have nonneg (z : G) : 0 ≤ q z := by
    rcases s z with a|a <;> rcases s (z+p) with b|b <;> simp [q,diff,a,b]
  have val (z : G) (hz : z ∈ A) : q z = 4 := by
    have fx := (mem_filter.mp hx).2
    have fy := (mem_filter.mp hy).2
    have perq (w : G) : q (w+u) = q w := by
      simp only [q,diff,per,add_right_comm w u p]
    simp only [A,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> try rw [perq]
    all_goals simp [q,diff,xp,yp,fx,fy]
  have le := sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun i _ _ => nonneg i)
  rw [sum_congr rfl val,sum_const,cardA,nsmul_eq_mul] at le
  have sh : ∑ z, f (z+p) = ∑ z, f z := Equiv.sum_comp (Equiv.addRight p) _
  unfold q at le
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_univ,size,nsmul_eq_mul,
      sh] at le
  unfold ac
  omega

open scoped Classical in
theorem pos_period (s : IsSign f) (q : IsQuad f) {p : G}
    (pos : 0 < ac f p) : ∀ x, f (x+p) = f x := by
  obtain ⟨χ,t,add,e⟩ := q p
  have one (x : G) : diff f p x = 1 := by
    have a : ac f p = diff f p 0 * ∑ z, χ z := by
      rw [ac,mul_sum]
      exact sum_congr rfl fun z _ => e z
    rcases char_sum _ t add with r|r
    · have val : χ x = 1 := by
        have h : ∑ z, (1 - χ z) = 0 := by simp [sum_sub_distrib,r]
        have nn (z : G) : 0 ≤ 1 - χ z := by rcases t z with h|h <;> omega
        have := (sum_eq_zero_iff_of_nonneg fun z _ => nn z).mp h x (mem_univ x)
        omega
      rw [e,val,mul_one]
      rw [a,r] at pos
      rcases s.diff_sign p 0 with h|h
      · exact h
      rw [h,neg_one_mul] at pos
      omega
    rw [a,r,mul_zero] at pos
    omega
  intro x
  have h := one x
  rw [diff] at h
  rcases s x with a|a <;> rw [a] at h ⊢ <;> omega

omit [Fintype G] in
theorem shift_quad (q : IsQuad f) (x : G) : IsQuad (fun z => f (x+z)) := by
  intro p
  obtain ⟨χ,s,a,e⟩ := q p
  refine ⟨χ,s,a,fun z => ?_⟩
  simp only [diff,add_zero,← add_assoc]
  change diff f p (x+z) = diff f p x * χ z
  rw [e (x+z),e x,a,mul_assoc]

open scoped Classical in
theorem big_quad {H : AddSubgroup V} (size : Fintype.card H = 32)
    {g : V → ℤ} (s : IsSign g) (q : IsQuad g)
    {x : V} (hi : 16 < ∑ h : H, g (x + h.val)) (z : V) :
    (∑ h : H, g (z+h.val)) = 0 ∨ (∑ h : H, g (z+h.val)) = 32 ∨
    (∑ h : H, g (z+h.val)) = -32 := by
  have const (h : H) : g (x+h.val) = g x := by
    by_contra ne
    have b := ((shift_quad q x).restrict H).small (fun i => s _) h (by simpa using ne)
    rw [size] at b
    omega
  obtain ⟨χ,t,add,e⟩ := q (z-x)
  let ψ (h : H) := χ h.val
  have ee (h : H) : g (z+h.val) = (g x * diff g (z-x) 0 * χ x) * ψ h := by
    have b := e (x+h.val)
    rw [diff,const,add_right_comm,show x+(z-x)=z by simp,add] at b
    change _ = _ * χ h.val
    rw [mul_assoc,mul_assoc,← b]
    rcases s x with a|a <;> simp [a]
  simp_rw [ee]
  rw [← mul_sum]
  rcases char_sum ψ (fun h => t _) (fun i j => add _ _) with a|a
  · rw [a,size]
    rcases s x with b|b <;> rcases s.diff_sign (z-x) 0 with c|c <;>
      rcases t x with d|d <;> rw [b,c,d] <;> decide
  exact Or.inl (by rw [a,mul_zero])

end LeanPool.BinaryThreeWeight.Unrestricted.Flats
