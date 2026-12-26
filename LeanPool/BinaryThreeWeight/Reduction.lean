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

public import LeanPool.BinaryThreeWeight.Solution
import all LeanPool.BinaryThreeWeight.Moments
import all LeanPool.BinaryThreeWeight.Involutions
import Mathlib.Tactic.Ring

/-! First reduction for a coordinate permutation consisting of sixteen 3-cycles. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight
open Finset

/-- Codewords fixed under pullback along p. -/
def fixedSubcode (C : Code) (p : Equiv.Perm Position) : Submodule (ZMod 2) C where
  carrier := {x | ∀ i, x.val (p i) = x.val i}
  zero_mem' _ := rfl
  add_mem' {_ _} hx hy i := congrArg₂ (· + ·) (hx i) (hy i)
  smul_mem' a _ hx i := congrArg (a * ·) (hx i)

-- An invariant set disjoint from the fixed points has size divisible by three.
open scoped Classical in
private theorem three_dvd {α : Type*} [Fintype α] (p : Equiv.Perm α)
    (cube : ∀ i, p (p (p i)) = i) (P : α → Prop) [DecidablePred P]
    (inv : ∀ i, P (p i) ↔ P i) (free : ∀ i, P i → p i ≠ i) :
    3 ∣ (univ.filter P).card := by
  let e := Fintype.equivFin α
  let f (i : α) : ℕ := if P i ∧ e i < e (p i) ∧ e i < e (p (p i)) then 1 else 0
  have step (i : α) : (if P i then 1 else 0 : ℕ) = f i + f (p i) + f (p (p i)) := by
    by_cases h : P i
    · have a : e (p i) ≠ e i := e.injective.ne (free i h)
      have b : e (p (p i)) ≠ e (p i) := e.injective.ne (free _ ((inv i).mpr h))
      have c : e (p (p i)) ≠ e i := by
        intro eq
        have := congrArg p (e.injective eq)
        rw [cube] at this
        exact free i h this.symm
      simp only [f, inv, h, true_and, ite_true, cube]
      split_ifs <;> omega
    · simp [f, inv, h]
  refine ⟨∑ i, f i, ?_⟩
  rw [card_filter]
  simp_rw [step]
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp p (fun i => f (p i)),
      Equiv.sum_comp p f]
  omega

open scoped Classical in
/-- On these coordinate cycles, every nonzero fixed word has weight 24. -/
theorem weight_of_fixed (C : Code) (hw : AllowedWeights C) (p : Equiv.Perm Position)
    (cube : ∀ i, p (p (p i)) = i) (free : ∀ i, p i ≠ i)
    (x : C) (hx : x ∈ fixedSubcode C p) (hne : x ≠ 0) : weight x.val = 24 := by
  have inv : ∀ i, x.val (p i) = x.val i := hx
  have h : 3 ∣ weight x.val := three_dvd p cube (fun i => x.val i ≠ 0)
    (fun i => by rw [inv]) (fun i _ => free i)
  have := hw x hne
  omega

open scoped Classical in
private def signBit (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

open scoped Classical in
/-- On any constant-weight-24 subcode, every additive coordinate label
occurs equally often, including the zero label. -/
theorem label_multiplicity {C : Code} (D : Submodule (ZMod 2) C) [Fintype D]
    (hw : ∀ x : D, x ≠ 0 → weight x.val.val = 24) (φ : D →+ ZMod 2) :
    Nat.card D * (univ.filter fun i : Position => ∀ x : D, x.val.val i = φ x).card = 48 := by
  let f (x : D) (i : Position) := signBit (x.val.val i)
  have row (x : D) : ∑ i, f x i = if x = 0 then 48 else 0 := by
    have bit (i : Position) : f x i = 1 - (if x.val.val i ≠ 0 then 2 else 0 : ℤ) := by
      by_cases h : x.val.val i = 0 <;> simp [f, signBit, h]
    by_cases h : x = 0
    · subst x; simp [f, signBit]
    · have w := hw x h
      unfold weight hammingNorm at w
      simp only [bit, sum_sub_distrib, sum_ite, sum_const_zero, add_zero, sum_const,
        nsmul_eq_mul, card_univ, Fintype.card_fin, w, ite_eq_right h]
      decide
  let g (x : D) (i : Position) := f x i * signBit (φ x)
  have total : ∑ x : D, ∑ i, g x i = 48 := by
    simp only [g, ← sum_mul, row, ite_mul, zero_mul]
    simp [signBit]
  have col (i : Position) : (∑ x : D, g x i) =
      if ∀ x : D, x.val.val i = φ x then (Fintype.card D : ℤ) else 0 := by
    split_ifs with all
    · have sq : ∀ z : ZMod 2, signBit z * signBit z = 1 := by decide
      simp [g, f, all, sq]
    · obtain ⟨u, hu⟩ := Classical.not_forall.mp all
      have step (x : D) : g (x + u) i = - g x i := by
        have neg : ∀ a b c d : ZMod 2, c ≠ d →
            signBit (a+c) * signBit (b+d) = -(signBit a * signBit b) := by decide
        simp only [g, f, map_add]
        exact neg _ _ _ _ hu
      have e := Equiv.sum_comp (Equiv.addRight u) (fun x => g x i)
      change (∑ x, g (x + u) i) = ∑ x, g x i at e
      simp only [step, sum_neg_distrib] at e
      omega
  rw [sum_comm] at total
  simp only [col, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul] at total
  rw [Nat.card_eq_fintype_card, mul_comm]
  rw [← Int.natCast_mul] at total
  exact Int.ofNat_injective total

open scoped Classical in
/-- The fixed code has either two or eight words, so its dimension is 1 or 3.
This part uses no projectivity or full-support hypothesis. -/
theorem fixed_size_of_three_cycles (C : Code) (dim : Module.finrank (ZMod 2) C = 9)
    (hw : AllowedWeights C) (p : Equiv.Perm Position) (hp : Preserves C p)
    (cube : ∀ i, p (p (p i)) = i) (free : ∀ i, p i ≠ i) :
    Nat.card (fixedSubcode C p) = 2 ∨ Nat.card (fixedSubcode C p) = 8 := by
  let D := fixedSubcode C p
  let : Fintype C := Fintype.ofFinite C
  let : Fintype D := Fintype.ofFinite D
  let f (x : C) : C := ⟨_, hp x⟩
  have f3 (x : C) : f (f (f x)) = x := by
    apply Subtype.ext
    funext i
    exact congrArg x.val (cube i)
  let q : Equiv.Perm C := ⟨f, fun x => f (f x), f3, f3⟩
  have fixed (x : C) : x ∈ D ↔ q x = x := by
    change (∀ i, x.val (p i) = x.val i) ↔ _
    exact ⟨fun h => Subtype.ext (funext h), fun h i => congrFun (congrArg Subtype.val h) i⟩
  have moved : 3 ∣ (univ.filter fun x : C => x ∉ D).card := by
    apply three_dvd q f3
    · intro x
      simp only [fixed, q.injective.eq_iff]
    · intro x hx h
      exact hx ((fixed x).mpr h)
  have hcard : Fintype.card C = 512 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), dim, ZMod.card]
    decide
  have split := card_filter_add_card_filter_not (s := univ) (fun x : C => x ∈ D)
  have fixedCard : Fintype.card D = (univ.filter fun x : C => x ∈ D).card :=
    Fintype.card_subtype (fun x : C => x ∈ D)
  rw [← fixedCard, card_univ, hcard] at split
  have uniform := label_multiplicity D (fun x hx =>
    weight_of_fixed C hw p cube free x.val x.property
      (fun h => hx (Subtype.ext h))) 0
  rw [Nat.card_eq_fintype_card] at uniform
  have divides : Fintype.card D ∣ 48 := ⟨_, uniform.symm⟩
  have bound := Nat.le_of_dvd (by decide : 0 < 48) divides
  have test : ∀ n : Fin 49, n.val ∣ 48 → n.val % 3 = 2 → n.val = 2 ∨ n.val = 8 := by
    decide
  change Nat.card D = 2 ∨ Nat.card D = 8
  rw [Nat.card_eq_fintype_card]
  have rem : Fintype.card D % 3 = 2 := by omega
  exact test ⟨Fintype.card D, Nat.lt_succ_of_le bound⟩ divides rem

open scoped Classical in
/-- Equal first two coordinates contribute either 48 or zero diagonal
terms for each fixed third coordinate, even in the presence of zero columns. -/
private theorem pairs_even_all (C : Code) (k : Position) : (2:ℤ) ∣ pairCount C k := by
  let f (i j : Position) : ℤ := if i < j then indicator C i j k else 0
  have diag (i : Position) : indicator C i i k = indicator C k k k := by
    have twice : ∀ z : ZMod 2, z+z = 0 := by decide
    simp only [indicator, Triple, twice, zero_add]
  have step (i j : Position) : indicator C i j k =
      f i j + f j i + if i = j then indicator C k k k else 0 := by
    rcases lt_trichotomy i j with h|h|h
    · simp [f,h,h.ne,not_lt.mpr h.le]
    · subst j; simp [f,diag i]
    · simp [f,h,h.ne',not_lt.mpr h.le,swap_indicator C i j k]
  have rev : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  unfold pairCount
  conv_rhs => arg 2; ext i; arg 2; ext j; rw [step i j]
  simp [sum_add_distrib, rev]
  omega

open scoped Classical in
/-- The zero-column correction in the third moment is a multiple of 64. -/
theorem corrected_moment (C : Code) [Fintype C] (hw : AllowedWeights C) :
    ∃ z : ℤ, (Fintype.card C : ℤ) * ((∑ k, pairCount C k) - 64*z) = 107520 := by
  let z : ℤ := ∑ i, if ∀ x, ev C i x = 0 then (1:ℤ) else 0
  have first : ∑ x : C, signedWeight x.val = (Fintype.card C : ℤ) * z := by
    unfold signedWeight z
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro i _
    change (∑ x, sign (ev C i x)) = _
    rw [orthogonal]
    split <;> simp
  have row (x : C) : (signedWeight x.val)^3 =
      64 * signedWeight x.val + (if x = 0 then 107520 else 0) := by
    by_cases h : x = 0
    · subst x; simp [signed_eq, weight, hammingNorm]
    · rw [ite_eq_right h, signed_eq]
      rcases hw x h with h|h|h <;> norm_num [h]
  have moment : ∑ x : C, (signedWeight x.val)^3 =
      64 * ((Fintype.card C : ℤ) * z) + 107520 := by
    simp_rw [row]
    rw [sum_add_distrib,← mul_sum,first]
    simp
  have expand (x : C) : (signedWeight x.val)^3 =
      ∑ k, ∑ i, ∑ j, sign (x.val i) * sign (x.val j) * sign (x.val k) := by
    simp only [← sum_mul, ← mul_sum, signedWeight]
    ring
  simp_rw [expand] at moment
  have reorder :
      (∑ x : C, ∑ k, ∑ i, ∑ j, sign (x.val i) * sign (x.val j) * sign (x.val k)) =
        ∑ k, ∑ i, ∑ j, ∑ x : C, sign (x.val i) * sign (x.val j) * sign (x.val k) := by
    rw [sum_comm]
    apply sum_congr rfl; intro k _
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    rw [sum_comm]
  rw [reorder] at moment
  simp_rw [triple_character, ← mul_sum] at moment
  change (Fintype.card C : ℤ) * (∑ k, pairCount C k) = _ at moment
  refine ⟨z, ?_⟩
  rw [mul_sub,moment]; ring

open scoped Classical in
theorem dimension_le_nine (C : Code) (hw : AllowedWeights C) :
    Module.finrank (ZMod 2) C ≤ 9 := by
  let : Fintype C := Fintype.ofFinite C
  obtain ⟨z,moment⟩ := corrected_moment C hw
  have evenCount : (2 : ℤ) ∣ (∑ k, pairCount C k) - 64*z :=
    dvd_sub (dvd_sum fun k _ => pairs_even_all C k) (by omega)
  by_contra! big
  have dv : 1024 ∣ Fintype.card C := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    exact pow_dvd_pow 2 (show 10 ≤ Module.finrank (ZMod 2) C by omega)
  have bad := mul_dvd_mul (Int.natCast_dvd_natCast.mpr dv) evenCount
  rw [moment] at bad
  exact (by decide : ¬ (2048 : ℤ) ∣ 107520) bad

open scoped Classical in
theorem dimension_at_most_nine (C : Code) (_hs : FullSupport C) (hw : AllowedWeights C) :
    Module.finrank (ZMod 2) C ≤ 9 := dimension_le_nine C hw

open scoped Classical in
/-- The parity obstruction remains valid if zero coordinates are allowed. -/
theorem involution_fixes_even_with_zeros (C : Code) (dim : Module.finrank (ZMod 2) C = 9)
    (hw : AllowedWeights C) (p : Equiv.Perm Position) (hp : Preserves C p)
    (inv : ∀ i, p (p i) = i) : ∃ i, p i = i := by
  let : Fintype C := Fintype.ofFinite C
  have hc : Fintype.card C = 512 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), dim, ZMod.card]
    decide
  obtain ⟨z,t⟩ := corrected_moment C hw
  rw [hc] at t
  by_contra! free
  let f (i : Position) := if i < p i then pairCount C i else 0
  have e (i : Position) : pairCount C i = f i + f (p i) := by
    rcases lt_trichotomy i (p i) with h|h|h
    · simp [f,inv,h,not_lt.mpr h.le]
    · exact (free i h.symm).elim
    · simp [f,inv,h,not_lt.mpr h.le,invariant_pairs C p hp inv]
  have d : (2:ℤ) ∣ ∑ i, f i := by
    apply dvd_sum
    intro i _
    unfold f
    split
    · exact pairs_even_all C i
    exact dvd_zero _
  have s := sum_congr (s₁ := univ) rfl fun i _ => e i
  rw [sum_add_distrib,Equiv.sum_comp p f] at s
  rw [s] at t
  omega

theorem even_cycles_excluded (C : Code) (dim : Module.finrank (ZMod 2) C = 9)
    (hw : AllowedWeights C) (p : Equiv.Perm Position)
    (hp : Preserves C p) (m : ℕ) (positive : 0 < m) :
    ¬ ∀ i : Position, Function.minimalPeriod p i = 2 * m := by
  intro periods
  have invol (i : Position) : (p ^ m) ((p ^ m) i) = i := by
    have t := Function.isPeriodicPt_minimalPeriod p i
    rw [periods i] at t
    change (p : Position → Position)^[2*m] i = i at t
    rw [two_mul, Function.iterate_add_apply] at t
    simpa only [Equiv.Perm.coe_pow] using t
  obtain ⟨i, hi⟩ := involution_fixes_even_with_zeros C dim hw (p^m) (preserves_pow C p hp m) invol
  have short : Function.IsPeriodicPt p m i := by
    change (p : Position → Position)^[m] i = i
    simpa only [Equiv.Perm.coe_pow] using hi
  have large := short.minimalPeriod_dvd
  rw [periods i] at large
  have := Nat.le_of_dvd positive large
  omega

end LeanPool.BinaryThreeWeight
