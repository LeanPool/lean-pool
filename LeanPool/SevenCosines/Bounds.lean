/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Data.Fintype.Pigeonhole

/-! # Bounds on roots of low-degree polynomial equations -/

@[expose] public section

open Polynomial Finset
namespace Sept
noncomputable section
variable {K ι : Type} [Field K] {x : ι → K}

theorem vanishes (s : Finset ι) (hx : Function.Injective x) (p : K[X]) {d : ℕ}
    (deg : p.natDegree ≤ d) (hs : d < s.card)
    (h : ∀ i ∈ s, p.eval (x i) = 0) : p = 0 := by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
    (hx.comp (Subtype.val_injective : Function.Injective (@Subtype.val ι (· ∈ s))))
  · exact fun i ↦ h i i.prop
  · rw [Fintype.card_coe]
    exact deg.trans_lt hs

theorem quad (s : Finset ι) (hx : Function.Injective x) (a b c : K)
    (hs : 2 < s.card) (h : ∀ i ∈ s, a * x i ^ 2 + b * x i + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have H := vanishes s hx (C a * X ^ 2 + C b * X + C c) (by compute_degree) hs
    (by simpa using h)
  have f := fun n ↦ congrArg (fun p : K[X] ↦ p.coeff n) H
  simpa [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] using
    And.intro (f 2) (And.intro (f 1) (f 0))

theorem split_card (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun i ↦ ¬p i)).card = s.card :=
  card_filter_add_card_filter_not ..

theorem away (s : Finset ι) (hx : Function.Injective x) [DecidableEq K] :
    s.card ≤ (s.filter fun i ↦ x i ≠ 0).card + 1 := by
  have h : (s.filter fun i ↦ x i = 0).card ≤ 1 := card_le_one.mpr fun i hi j hj ↦
    hx ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have e := split_card s (fun i ↦ x i = 0)
  change _ + (s.filter fun i ↦ x i ≠ 0).card = _ at e
  omega

variable [CharZero K]
theorem complement (s : Finset ι) (hx : Function.Injective x) (a b c d : K)
    (hc : c ≠ 0) (hd : d ≠ 0) (xx yy : ι → K) (e f : K)
    (hs : ∀ i ∈ s, xx i ^ 2 = 4 - x i ^ 2)
    (ht : ∀ i ∈ s, yy i ^ 2 = e + f * (a + b * x i) ^ 2)
    (hu : ∀ i ∈ s, yy i = c + d * xx i) : s.card ≤ 4 := by
  by_contra! h
  let q : K[X] := C e + C f * (C a + C b * X) ^ 2 - C c ^ 2 - C d ^ 2 * (C 4 - X ^ 2)
  have hp := vanishes s hx (q ^ 2 - C (4 * c ^ 2 * d ^ 2) * (C 4 - X ^ 2))
    (by unfold q; compute_degree) h (by
      intro i hi
      simp only [q, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      rw [← ht i hi, hu i hi, ← hs i hi]
      ring)
  have h2 := congrArg (fun p : K[X] ↦ p.eval 2) hp
  have h3 := congrArg (fun p : K[X] ↦ p.eval (-2)) hp
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_zero] at h2 h3
  have h4 : q.eval 2 = 0 := by
    norm_num at h2
    exact h2
  have h5 : q.eval (-2) = 0 := by
    norm_num at h3
    exact h3
  have h6 := congrArg (fun p : K[X] ↦ p.eval 0) hp
  simp only [eval_sub, eval_add, eval_C, eval_mul, eval_pow, eval_X, mul_neg, even_two,
    Even.neg_pow, map_mul,
    map_pow, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, eval_zero,
    q] at h4 h5 h6
  have h7 := congrArg (fun p : K[X] ↦ p.eval 1) hp
  simp only [map_mul, map_pow, eval_sub, eval_pow, eval_add, eval_C, eval_mul, eval_X, mul_one,
    one_pow,
    eval_zero, q] at h7
  have hb : f * a * b = 0 := by linear_combination h4 / 8 - h5 / 8
  have hh : e + f * a ^ 2 - c ^ 2 - d ^ 2 * 4 = -4 * (f * b ^ 2 + d ^ 2) := by
    linear_combination h4 / 2 + h5 / 2
  have h8 : 16 * (f * b ^ 2 + d ^ 2) ^ 2 = 16 * c ^ 2 * d ^ 2 := by
    linear_combination h6 - (e + f * a ^ 2 - c ^ 2 - d ^ 2 * 4 - 4 * (f * b ^ 2 + d ^ 2)) * hh
  have h9 : 9 * (f * b ^ 2 + d ^ 2) ^ 2 = 12 * c ^ 2 * d ^ 2 := by
    linear_combination h7 - (e + f * (a + b) ^ 2 - c ^ 2 - d ^ 2 * 3 - 3 * (f * b ^ 2 + d ^ 2)) *
      (hh + 2 * hb)
  have hn : c ^ 2 * d ^ 2 = 0 := by linear_combination 3 / 16 * h8 - 1 / 3 * h9
  exact (mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 hd)) hn

end
end Sept
