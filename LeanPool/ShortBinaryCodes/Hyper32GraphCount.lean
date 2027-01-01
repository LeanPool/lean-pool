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

public import LeanPool.ShortBinaryCodes.Hyper32GraphBase
public import LeanPool.ShortBinaryCodes.Aut32Transfer
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite

/-! Two anchor images bound the group. We use common-neighbor counts
and one occurrence of a four-column equality. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hyper32.Graph
open Finset Sep32
open Group32 (I link total total_eq common)

/-- For fixed r and i, sum (1+A(i,j)) (1+A(r,j)) B(r,j)^2
over j. Here A is the adjacency matrix and B counts common neighbors. -/
def weight (G : Edges) (r i : I) : ℕ :=
  total 32 (fun j =>
    (if link G i j then 2 else 1) * (if link G r j then 2 else 1) * common G r j ^ 2)

variable {G : Edges} {C : Space 32}

theorem weight_eq (e : Models C G) {p : P} (h : p ∈ isometries C) (r i : I) :
    weight G (p r) (p i) = weight G r i := by
  have known (x y : I) : common G (p x) (p y) = common G x y := by
    unfold common
    rw [total_eq,total_eq]
    symm
    apply Fintype.sum_equiv p
    intro k
    rw [link_eq e h,link_eq e h]
  unfold weight
  rw [total_eq,total_eq]
  symm
  apply Fintype.sum_equiv p
  intro j
  rw [link_eq e h,link_eq e h,known]

theorem anchored (e : Models C G) {p : P} (hp : p ∈ isometries C)
    {r : I} (hr : p r = r) {v : I → ℕ} (hv : ∀ i, weight G r i = v i) (i : I) :
    v (p i) = v i := by
  have eq := weight_eq e hp r i
  rw [hr,hv,hv] at eq
  exact eq

/-- Normalize the image of x, then record the image of y under the normalized
permutation. If the pointwise stabilizer is trivial this is injective. -/
theorem two_images (C : Space 32) (x y : I) (s t : Finset I)
    (hx : ∀ p ∈ isometries C, p x ∈ s)
    (hy : ∀ p ∈ isometries C, p x = x → p y ∈ t)
    (fixed : ∀ p ∈ isometries C, p x = x → p y = y → p = 1) :
    Group32.order C ≤ s.card * t.card := by
  classical
  let H := isometries C
  let z (i : I) : H := if e : ∃ p : H, p.val x = i then Classical.choose e else 1
  have hz (p : H) : (z (p.val x)).val x = p.val x := by
    have h : ∃ q : H, q.val x = p.val x := ⟨p,rfl⟩
    unfold z
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  have intro_y (p : H) : (z (p.val x)).val.symm (p.val y) ∈ t :=
    hy ((z (p.val x)).val⁻¹ * p.val)
      (H.mul_mem (H.inv_mem (z (p.val x)).property) p.property)
      ((z (p.val x)).val.symm_apply_eq.mpr (hz p).symm)
  let f (p : H) : ↥s × ↥t :=
    (⟨p.val x,hx _ p.property⟩,⟨(z (p.val x)).val.symm (p.val y),intro_y p⟩)
  have injective : Function.Injective f := by
    intro p q he
    have h₁ : p.val x = q.val x := congrArg (fun u : ↥s × ↥t => u.1.val) he
    have eq : (z (p.val x)).val.symm (p.val y) = (z (q.val x)).val.symm (q.val y) :=
      congrArg (fun u : ↥s × ↥t => u.2.val) he
    rw [h₁] at eq
    have h₂ := (z (q.val x)).val.symm.injective eq
    apply Subtype.ext
    apply inv_mul_eq_one.mp
    exact fixed _ (H.mul_mem (H.inv_mem p.property) q.property)
      (p.val.symm_apply_eq.mpr h₁.symm) (p.val.symm_apply_eq.mpr h₂.symm)
  rw [Group32.order_isometries]
  exact (Nat.card_le_card_of_injective f injective).trans_eq
    (by rw [Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
      Fintype.card_coe,Fintype.card_coe])

/-- In the first four models, fibers off the first n coordinates are singletons.
Here n=2 if 0 and 1 are a repeated column, and n=1 otherwise. -/
abbrev PairTest (G : Edges) (d v : I → ℕ) (n : ℕ) :=
  0 < n ∧ n ≤ 2 ∧
  total 32 (fun i => if i.val < n then 1 else 0) = n ∧
  (∀ i : I, weight G i i = d i) ∧
  (∀ i : I, weight G 2 i = v i) ∧
  total 32 (fun i => if d i = d 2 then 1 else 0) = 10 ∧
  ∀ i j : I, d i = d j → v i = v j → i = j ∨ (i.val < n ∧ j.val < n)

theorem pair_bound {d v : I → ℕ} {n : ℕ}
    (e : Models C G) (test : PairTest G d v n) :
    Group32.order C ≤ 10 * n := by
  obtain ⟨nonzero,small,bsize,hd,hv,asize,sep⟩ := test
  let a := univ.filter fun i : I => d i = d 2
  let b := univ.filter fun i : I => i.val < n
  have ha : a.card = 10 := by
    unfold a
    rw [card_filter,← total_eq]
    exact asize
  have hb : b.card = n := by
    unfold b
    rw [card_filter,← total_eq]
    exact bsize
  have diagonal (p : P) (hp : p ∈ isometries C) (i : I) : d (p i) = d i := by
    rw [← hd,← hd,weight_eq e hp]
  have identify (p : P) (hp : p ∈ isometries C) (h2 : p 2 = 2) (i : I) :
      p i = i ∨ ((p i).val < n ∧ i.val < n) :=
    sep _ _ (diagonal p hp i) (anchored e hp h2 hv i)
  have hn : a.card * b.card = 10 * n := by rw [ha,hb]
  rw [← hn]
  apply two_images C 2 0 a b
  · exact fun p hp => mem_filter.mpr ⟨mem_univ _,diagonal p hp 2⟩
  · intro p hp h2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases identify p hp h2 0 with h|h
    · rw [h]
      exact nonzero
    · exact h.1
  · intro p hp h2 h0
    apply Equiv.ext
    intro i
    change p i = i
    rcases identify p hp h2 i with h|h
    · exact h
    · by_cases hi : i = 0
      · subst i; exact h0
      have ne : p i ≠ 0 := fun he => hi (p.injective (he.trans h0.symm))
      omega

/-- The last model needs the four-column relation in addition to its graph. -/
abbrev TripleTest (G : Edges) (u v z : I → ℕ) :=
  (∀ i : I, weight G 0 i = u i) ∧
  (∀ i : I, weight G 2 i = v i) ∧
  (∀ i : I, weight G 5 i = z i) ∧
  total 32 (fun i => if u i = u 2 then 1 else 0) = 5 ∧
  (∀ i : I, u i = u 5 → v i = v 5 → i = 5 ∨ i = 26) ∧
  ∀ i j : I, u i = u j → v i = v j → z i = z j → i = j

theorem triple_bound {u v z : I → ℕ} (e : Models C G) (asym : Asymmetry C)
    (test : TripleTest G u v z) : Group32.order C ≤ 160 := by
  obtain ⟨hu,hv,hz,hc,h5,uniq⟩ := test
  let s := univ.filter fun i : I => u i = u 2
  have hs : s.card = 5 := by
    unfold s
    rw [card_filter,← total_eq]
    exact hc
  have hb : (univ : Finset I).card * s.card = 160 := by
    rw [hs,card_univ,Fintype.card_fin]
  rw [← hb]
  apply two_images C 0 2 univ s
  · exact fun _ _ => mem_univ _
  · exact fun p hp h0 => mem_filter.mpr ⟨mem_univ _,anchored e hp h0 hu 2⟩
  intro p hp h0 h2
  have g0 := anchored e hp h0 hu
  have g2 := anchored e hp h2 hv
  have g5 := (h5 _ (g0 5) (g2 5)).resolve_right (asym p hp h0 h2)
  exact Equiv.ext fun i => uniq _ _ (g0 i) (g2 i) (anchored e hp g5 hz i)

end LeanPool.ShortBinaryCodes.General.Hyper32.Graph
