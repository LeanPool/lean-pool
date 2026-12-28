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

public import LeanPool.ShortBinaryCodes.Complete32

/-!
# Incidence numbers for the weight-twelve words of a binary [32,11,12] code

We count weight-twelve words in complements of the all-ones line. An odd
sum of three coordinate functionals selects one such complement. Varying
the third coordinate recovers the parameters of the two-design without
using a classification or assuming transitivity. Its first two moments
then determine the full intersection distribution.
-/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Design32
open Finset Sharp32
open Class32 (supp)
noncomputable section

open scoped Classical in
/-- Codewords of weight twelve, identified with their supports. -/
private def blocks (D : Space 32) : Finset D :=
  letI : Fintype D := Fintype.ofFinite D
  univ.filter fun x : D => wt x.val = 12

open scoped Classical in
private theorem mem_blocks {D : Space 32} {x : D} :
    x ∈ blocks D ↔ wt x.val = 12 := by
  simp [blocks]

open scoped Classical in
private theorem block_count (D : Space 32) (P : D → Prop) [DecidablePred P] :
    Nat.card {x : D // wt x.val = 12 ∧ P x} =
      ∑ x ∈ blocks D, if P x then 1 else 0 := by
  let : Fintype D := Fintype.ofFinite D
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← card_filter]
  simp only [blocks, filter_filter]

open scoped Classical in
/-- On the full parent, a graph associated to an odd functional is its kernel. -/
private theorem graph_mem (D : Space 32) (hu : ones ∈ D)
    (f : D →ₗ[ZMod 2] ZMod 2) (hf : f ⟨ones, hu⟩ = 1) (x : D) :
    x.val ∈ graph D f ↔ f x = 0 := by
  constructor
  · rintro ⟨y,hy⟩
    have e : y + f y • (⟨ones,hu⟩ : D) = x := Subtype.ext hy
    rw [← e, map_add, map_smul, hf, smul_eq_mul, mul_one]
    exact Class32.cancel _
  · intro h
    refine ⟨x,?_⟩
    change x.val + f x • ones = x.val
    rw [h, zero_smul, add_zero]

open scoped Classical in
private theorem count_section (D : Space 32) (he : ExtendedAllowed D)
    (hk : Module.finrank (ZMod 2) D = 11)
    (f : D →ₗ[ZMod 2] ZMod 2) (hf : f ⟨ones, he.1⟩ = 1) :
    (∑ x ∈ blocks D, if f x = 0 then 1 else 0) =
      if ∃ i, f = coordinate D i then 310 else 246 := by
  have hc : IsComplement D (graph D f) := by
    refine ⟨(disjoint_line_iff _).mpr ?_, (extension_graph D f).trans (extension_eq_self D he.1)⟩
    intro h
    exact one_ne_zero (hf.symm.trans ((graph_mem D he.1 f hf ⟨ones,he.1⟩).mp h))
  let : Fintype (graph D f) := Fintype.ofFinite _
  let e : {x : D // wt x.val = 12 ∧ f x = 0} ≃
      {y : graph D f // wt y.val = 12} := {
    toFun := fun x => ⟨⟨x.val.val, (graph_mem D he.1 f hf x.val).mpr x.property.2⟩, x.property.1⟩
    invFun := fun y =>
      let x : D := ⟨y.val.val, hc.le y.val.property⟩
      ⟨x, y.property, (graph_mem D he.1 f hf x).mp y.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hcnt : (∑ x ∈ blocks D, if f x = 0 then 1 else 0) = countAt (graph D f) 12 := by
    rw [← block_count D (fun x => f x = 0), Nat.card_congr e,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  have hz : 0 < zeros (graph D f) ↔ ∃ i, f = coordinate D i := by
    rw [zeros_pos_iff]
    exact exists_congr (graph_zero_iff D f)
  obtain ⟨hw,hr⟩ := complement_spec D he hk _ hc
  simp only [hcnt, ← hz]
  rcases spectrum _ hw hr with h|h <;> simp [h.1,h.2.1]

/-- The sum in the binary field of the entries at the three specified positions. -/
private def parity (D : Space 32) (i j k : Fin 32) : D →ₗ[ZMod 2] ZMod 2 :=
  coordinate D i + coordinate D j + coordinate D k

open scoped Classical in
private theorem parity_coord (D : Space 32) (hp : PairSumsDistinct D)
    (i j k : Fin 32) (hij : i ≠ j) :
    (∃ t, parity D i j k = coordinate D t) ↔ k = i ∨ k = j := by
  constructor
  · rintro ⟨t,h⟩
    have e (x : D) : x.val i + x.val j = x.val k + x.val t := by
      have g : x.val i + x.val j + x.val k = x.val t := LinearMap.congr_fun h x
      rw [← g]
      exact (by decide : ∀ u v : ZMod 2, u = v + (u + v)) _ _
    by_cases ht : k = t
    · apply False.elim
      apply hij
      apply Class32.single hp
      intro x
      apply (Class32.sumzero _ _).mp
      rw [e, ht, Class32.cancel]
    rcases Class32.pairs hp i j k t hij ht e with h'|h'
    · exact Or.inl h'.1.symm
    · exact Or.inr h'.2.symm
  · rintro (rfl|rfl)
    · refine ⟨j,LinearMap.ext fun x => ?_⟩
      exact (by decide : ∀ u v : ZMod 2, u + v + u = v) (x.val k) (x.val j)
    · refine ⟨i,LinearMap.ext fun x => ?_⟩
      exact (by decide : ∀ u v : ZMod 2, u + v + v = u) (x.val i) (x.val k)

private theorem pair_distinct (D : Space 32) (he : ExtendedAllowed D)
    (hk : Module.finrank (ZMod 2) D = 11) : PairSumsDistinct D := by
  have hc := coordinate_complement D he.1 0
  obtain ⟨hw,hr⟩ := complement_spec D he hk _ hc
  have h := (Class32.parents _ hw hr).1.2.2
  rw [hc.2] at h
  exact h

private theorem block_size (D : Space 32) (he : ExtendedAllowed D)
    (hk : Module.finrank (ZMod 2) D = 11) : (blocks D).card = 496 :=
  (extended_spectrum D he hk).2.1

open scoped Classical in
private theorem single_zero (D : Space 32) (he : ExtendedAllowed D)
    (hk : Module.finrank (ZMod 2) D = 11) (i : Fin 32) :
    (∑ x ∈ blocks D, if x.val i = 0 then 1 else 0) = 310 := by
  have h := count_section D he hk (coordinate D i) rfl
  rw [ite_eq_left ⟨i,rfl⟩] at h
  exact h

open scoped Classical in
private theorem single_one (D : Space 32) (he : ExtendedAllowed D)
    (hk : Module.finrank (ZMod 2) D = 11) (i : Fin 32) :
    (∑ x ∈ blocks D, if x.val i ≠ 0 then 1 else 0) = 186 := by
  have bit : ∀ u : ZMod 2, (if u = 0 then 1 else 0) + (if u ≠ 0 then 1 else 0) = 1 := by
    decide
  have h := sum_congr (s₁ := blocks D) rfl (fun x _ => bit (x.val i))
  rw [sum_add_distrib, single_zero D he hk i, sum_const, block_size D he hk, smul_eq_mul] at h
  omega

open scoped Classical in
private theorem parity_total (D : Space 32) (he : ExtendedAllowed D)
    (hk : Module.finrank (ZMod 2) D = 11) (i j : Fin 32) (hij : i ≠ j) :
    (∑ k : Fin 32, ∑ x ∈ blocks D, if x.val i + x.val j + x.val k = 0 then 1 else 0) =
      8000 := by
  have hp := pair_distinct D he hk
  have term (k : Fin 32) :
      (∑ x ∈ blocks D, if x.val i + x.val j + x.val k = 0 then 1 else 0) =
        246 + (if k = i then 64 else 0) + (if k = j then 64 else 0) := by
    have hf : parity D i j k ⟨ones,he.1⟩ = 1 :=
      (by decide : (1 : ZMod 2) + 1 + 1 = 1)
    have h := count_section D he hk (parity D i j k) hf
    simp only [parity_coord D hp i j k hij] at h
    change (∑ x ∈ blocks D, if parity D i j k x = 0 then 1 else 0) = _
    rw [h]
    by_cases hi : k = i
    · simp [hi,hij]
    by_cases hj : k = j
    · simp [hj,Ne.symm hij]
    simp [hi,hj]
  simp [term,sum_add_distrib]

open scoped Classical in
private theorem parity_row (x : Class32.Word) (hx : wt x = 12) (i j : Fin 32) :
    (∑ k : Fin 32, if x i + x j + x k = 0 then 1 else 0) =
      4 + 8 * (if x i = 0 then 1 else 0) + 8 * (if x j = 0 then 1 else 0) +
        16 * (if x i ≠ 0 ∧ x j ≠ 0 then 1 else 0) := by
  have n (u : ZMod 2) :
      (∑ k : Fin 32, if u + x k = 0 then 1 else 0) = if u = 0 then 20 else 12 := by
    rcases Class32.bit u with h|h
    · have all := card_filter_add_card_filter_not (s := (univ : Finset (Fin 32)))
        (p := fun k => x k = 0)
      change (univ.filter fun k => x k = 0).card + wt x = _ at all
      rw [card_univ, Fintype.card_fin] at all
      simp only [h, zero_add, ite_true, ← card_filter]
      omega
    · have bit : ∀ b : ZMod 2, 1 + b = 0 ↔ b ≠ 0 := by decide
      simp only [h, bit, one_ne_zero, ite_false, ← card_filter]
      exact hx
  rw [n]
  exact (by decide : ∀ a b : ZMod 2, (if a + b = 0 then 20 else 12) =
    4 + 8 * (if a = 0 then 1 else 0) + 8 * (if b = 0 then 1 else 0) +
      16 * (if a ≠ 0 ∧ b ≠ 0 then 1 else 0)) (x i) (x j)

open scoped Classical in
private theorem pair_sum (D : Space 32) (he : ExtendedAllowed D)
    (hk : Module.finrank (ZMod 2) D = 11) (i j : Fin 32) (hij : i ≠ j) :
    (∑ x ∈ blocks D, if x.val i ≠ 0 ∧ x.val j ≠ 0 then 1 else 0) = 66 := by
  have h := parity_total D he hk i j hij
  rw [sum_comm] at h
  have e := sum_congr (s₁ := blocks D) rfl
    (fun x hx => parity_row x.val (mem_blocks.mp hx) i j)
  rw [e] at h
  simp only [sum_add_distrib, ← mul_sum, single_zero D he hk, sum_const,
    smul_eq_mul, block_size D he hk] at h
  omega

open scoped Classical in
/-- Each point of the coordinate set lies in exactly 186 minimum supports. -/
theorem point_design (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (i : Fin 32) :
    Nat.card {x : D // wt x.val = 12 ∧ i ∈ supp x.val} = 186 := by
  rw [block_count]
  simpa [supp] using single_one D (Parent32.forced D hd hk) hk i

open scoped Classical in
/-- Each pair of distinct points lies in exactly 66 minimum supports. -/
theorem pair_design (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (i j : Fin 32) (hij : i ≠ j) :
    Nat.card {x : D // wt x.val = 12 ∧ i ∈ supp x.val ∧ j ∈ supp x.val} = 66 := by
  rw [block_count]
  simpa [supp] using pair_sum D (Parent32.forced D hd hk) hk i j hij

open scoped Classical in
/-- The parity count also determines the incidence of three distinct points. -/
theorem triple_design (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (i j k : Fin 32)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Nat.card {x : D // wt x.val = 12 ∧ i ∈ supp x.val ∧
      j ∈ supp x.val ∧ k ∈ supp x.val} = 22 := by
  have he := Parent32.forced D hd hk
  have hf : parity D i j k ⟨ones,he.1⟩ = 1 :=
    (by decide : (1 : ZMod 2) + 1 + 1 = 1)
  have ev := count_section D he hk (parity D i j k) hf
  simp only [parity_coord D (pair_distinct D he hk) i j k hij,
    ite_eq_right (not_or.mpr ⟨Ne.symm hik,Ne.symm hjk⟩)] at ev
  have row (x : D) :
      (if parity D i j k x = 0 then 1 else 0) +
        (if x.val i ≠ 0 then 1 else 0) + (if x.val j ≠ 0 then 1 else 0) +
        (if x.val k ≠ 0 then 1 else 0) +
        4 * (if x.val i ≠ 0 ∧ x.val j ≠ 0 ∧ x.val k ≠ 0 then 1 else 0) =
      1 + 2 * (if x.val i ≠ 0 ∧ x.val j ≠ 0 then 1 else 0) +
        2 * (if x.val i ≠ 0 ∧ x.val k ≠ 0 then 1 else 0) +
        2 * (if x.val j ≠ 0 ∧ x.val k ≠ 0 then 1 else 0) :=
    (by decide : ∀ a b c : ZMod 2,
      (if a+b+c = 0 then 1 else 0) + (if a ≠ 0 then 1 else 0) +
        (if b ≠ 0 then 1 else 0) + (if c ≠ 0 then 1 else 0) +
        4 * (if a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 then 1 else 0) =
      1 + 2 * (if a ≠ 0 ∧ b ≠ 0 then 1 else 0) +
        2 * (if a ≠ 0 ∧ c ≠ 0 then 1 else 0) +
        2 * (if b ≠ 0 ∧ c ≠ 0 then 1 else 0)) (x.val i) (x.val j) (x.val k)
  have e := sum_congr (s₁ := blocks D) rfl (fun x _ => row x)
  simp only [sum_add_distrib, ← mul_sum, ev, single_one D he hk, pair_sum D he hk i j hij,
    pair_sum D he hk i k hik, pair_sum D he hk j k hjk, sum_const, smul_eq_mul,
    block_size D he hk] at e
  rw [block_count]
  simp only [supp, mem_filter, mem_univ, true_and]
  omega

open scoped Classical in
private theorem overlap_sum (s : Finset (Fin 32)) (x : Class32.Word) :
    (s ∩ supp x).card = ∑ i ∈ s, if x i ≠ 0 then 1 else 0 := by
  rw [← card_filter]
  congr 1
  ext i
  simp [supp]

open scoped Classical in
private theorem overlap_square (s : Finset (Fin 32)) (x : Class32.Word) :
    (s ∩ supp x).card ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, if x i ≠ 0 ∧ x j ≠ 0 then 1 else 0 := by
  rw [overlap_sum, sq, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  exact (by decide : ∀ u v : ZMod 2,
    (if u ≠ 0 then 1 else 0) * (if v ≠ 0 then 1 else 0) =
      (if u ≠ 0 ∧ v ≠ 0 then 1 else 0)) _ _

open scoped Classical in
private theorem first_moment (D : Space 32) (he : ExtendedAllowed D)
    (hk : Module.finrank (ZMod 2) D = 11) (s : Finset (Fin 32)) :
    (∑ b ∈ blocks D, (s ∩ supp b.val).card) = s.card * 186 := by
  simp only [overlap_sum]
  rw [sum_comm]
  simp only [single_one D he hk, sum_const, smul_eq_mul]

open scoped Classical in
private theorem second_moment (D : Space 32) (he : ExtendedAllowed D)
    (hk : Module.finrank (ZMod 2) D = 11) (s : Finset (Fin 32)) :
    (∑ b ∈ blocks D, (s ∩ supp b.val).card ^ 2) = s.card * (s.card * 66 + 120) := by
  have pair (i j : Fin 32) :
      (∑ b ∈ blocks D, if b.val i ≠ 0 ∧ b.val j ≠ 0 then 1 else 0) =
        66 + (if i = j then 120 else 0) := by
    by_cases e : i = j
    · subst j
      simp only [and_self, single_one D he hk i, ite_true]
    rw [pair_sum D he hk i j e, ite_eq_right e, add_zero]
  simp only [overlap_square]
  rw [sum_comm]
  trans ∑ _i ∈ s, (s.card * 66 + 120)
  · apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    simp [pair,sum_add_distrib,hi]
  simp

open scoped Classical in
private theorem weight_add {D : Space 32} (a b : D) :
    wt a.val + wt b.val = wt (a+b).val + 2 * (supp a.val ∩ supp b.val).card := by
  rw [overlap_sum]
  simp only [wt, supp, card_filter, sum_filter, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  exact (by decide : ∀ u v : ZMod 2, (if u ≠ 0 then 1 else 0) + (if v ≠ 0 then 1 else 0) =
    (if u + v ≠ 0 then 1 else 0) + 2 * (if u ≠ 0 then (if v ≠ 0 then 1 else 0) else 0))
      (a.val i) (b.val i)

open scoped Classical in
private theorem overlap_cases {D : Space 32} (he : ExtendedAllowed D) (a b : D)
    (ha : wt a.val = 12) (hb : wt b.val = 12) (hne : b ≠ a) :
    (supp a.val ∩ supp b.val).card = 2 ∨
    (supp a.val ∩ supp b.val).card = 4 ∨
    (supp a.val ∩ supp b.val).card = 6 := by
  have w := weight_add a b
  have hz : a+b ≠ 0 := by
    intro e
    apply hne
    have aa : a+a = (0 : D) := Subtype.ext (Class32.cancelFun a.val)
    exact add_left_cancel (e.trans aa.symm)
  have ho : (a+b).val ≠ ones := by
    intro e
    rw [e,wt_ones] at w
    omega
  rcases he.2 _ hz ho with h|h|h <;> omega

open scoped Classical in
/-- For each minimum support, the other 495 meet it in two, four or six
points, with multiplicities 60, 255 and 180, respectively. -/
theorem intersection_numbers (D : Space 32)
    (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (a : D) (ha : wt a.val = 12) :
    Nat.card {b : D // wt b.val = 12 ∧ (supp a.val ∩ supp b.val).card = 2} = 60 ∧
    Nat.card {b : D // wt b.val = 12 ∧ (supp a.val ∩ supp b.val).card = 4} = 255 ∧
    Nat.card {b : D // wt b.val = 12 ∧ (supp a.val ∩ supp b.val).card = 6} = 180 := by
  have he := Parent32.forced D hd hk
  let m (b : D) := (supp a.val ∩ supp b.val).card
  let f (d : ℕ) (b : D) := if m b = d then 1 else 0
  have row (b : D) (hb : b ∈ blocks D) :
      1 = f 2 b + f 4 b + f 6 b + (if b = a then 1 else 0) ∧
      m b = 2 * f 2 b + 4 * f 4 b + 6 * f 6 b + 12 * (if b = a then 1 else 0) ∧
      m b ^ 2 = 4 * f 2 b + 16 * f 4 b + 36 * f 6 b + 144 * (if b = a then 1 else 0) := by
    by_cases e : b = a
    · subst b
      have hm : m a = 12 := by
        dsimp [m]
        rw [inter_self]
        exact ha
      simp [f,hm]
    have hc : m b = 2 ∨ m b = 4 ∨ m b = 6 :=
      overlap_cases he a b ha (mem_blocks.mp hb) e
    rcases hc with r|r|r <;> simp [f,e,r]
  have m0 := sum_congr (s₁ := blocks D) rfl (fun b hb => (row b hb).1)
  have m1 := sum_congr (s₁ := blocks D) rfl (fun b hb => (row b hb).2.1)
  have m2 := sum_congr (s₁ := blocks D) rfl (fun b hb => (row b hb).2.2)
  have self : (∑ b ∈ blocks D, if b = a then 1 else 0) = 1 := by
    simp [mem_blocks.mpr ha]
  have h1 : (∑ b ∈ blocks D, m b) = 2232 := by
    have h := first_moment D he hk (supp a.val)
    rw [show (supp a.val).card = 12 from ha] at h
    exact h
  have h2 : (∑ b ∈ blocks D, m b ^ 2) = 10944 := by
    have h := second_moment D he hk (supp a.val)
    rw [show (supp a.val).card = 12 from ha] at h
    exact h
  simp only [sum_add_distrib, ← mul_sum, self, h1, h2, sum_const, smul_eq_mul,
    block_size D he hk] at m0 m1 m2
  simp only [block_count]
  change (∑ b ∈ blocks D, f 2 b) = 60 ∧ (∑ b ∈ blocks D, f 4 b) = 255 ∧
    (∑ b ∈ blocks D, f 6 b) = 180
  omega

open scoped Classical in
/-- The intersection count used in the weight-six coset multiplicities. -/
theorem intersections (D : Space 32)
    (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) :
    ∀ a : D, wt a.val = 12 →
      Nat.card {b : D // wt b.val = 12 ∧ (supp a.val ∩ supp b.val).card = 6} = 180 :=
  fun a ha => (intersection_numbers D hd hk a ha).2.2

end
end LeanPool.ShortBinaryCodes.General.Design32
