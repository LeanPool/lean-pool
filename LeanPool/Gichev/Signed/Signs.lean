/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The signs in the intersection count

The sign at a vanishing moment is chosen before splitting a multiple
intersection. This implements the full penalty even when the degree is
negative, and the zero-degree case incurs zero cost.
-/

@[expose] public section

open Finset
noncomputable section
namespace ForgetDB.Harmonics.Signed

/-- The integer sign of a real number, with value zero at zero. -/
def sgn (x : ℝ) : ℤ := if 0 < x then 1 else if x < 0 then -1 else 0

/-- The sign of a nonzero moment, with a zero moment assigned `1` for negative degree and `-1`
otherwise. -/
def assigned (ω : ℝ) (d : ℤ) : ℤ :=
  if ω = 0 then (if d < 0 then 1 else -1) else sgn ω

variable {P R : Type} [Fintype P] [Fintype R]

/-- The sum of absolute degrees with negative weight exactly where the moment times the degree is
nonpositive. -/
def count (ω : P → ℝ) (d : P → ℤ) : ℤ :=
  (∑ p, |d p|) - 2 * ∑ p ∈ univ.filter (fun p => ω p * (d p : ℝ) ≤ 0), |d p|

theorem assigned_ne (ω : ℝ) (d : ℤ) : assigned ω d ≠ 0 := by
  rcases lt_trichotomy ω 0 with h | h | h
  · simp [assigned, sgn, h, h.ne, h.not_gt]
  · rw [assigned, ite_eq_left h]; split <;> decide
  · simp [assigned, sgn, h, h.ne']

theorem assigned_weight (ω : ℝ) (d : ℤ) :
    assigned ω d * d = |d| - 2 * (if ω * (d : ℝ) ≤ 0 then |d| else 0) := by
  rcases lt_trichotomy d 0 with hd | hd | hd
  · have hd' : (d : ℝ) < 0 := by exact_mod_cast hd
    rw [abs_of_neg hd]
    rcases lt_trichotomy ω 0 with h | h | h
    · simp [assigned, sgn, h.ne, h.not_gt, h, (mul_pos_of_neg_of_neg h hd').not_ge]
    · simp [assigned, h, hd]; omega
    · simp [assigned, sgn, h.ne', h, (mul_neg_of_pos_of_neg h hd').le]; omega
  · simp [hd]
  · have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    rw [abs_of_pos hd]
    rcases lt_trichotomy ω 0 with h | h | h
    · simp [assigned, sgn, h.ne, h.not_gt, h, (mul_neg_of_neg_of_pos h hd').le]; omega
    · simp [assigned, h, hd.not_gt]; omega
    · simp [assigned, sgn, h.ne', h, (mul_pos h hd').not_ge]

theorem count_eq (ω : P → ℝ) (d : P → ℤ) :
    count ω d = ∑ p, assigned (ω p) (d p) * d p := by
  simp_rw [assigned_weight]
  rw [sum_sub_distrib, ← mul_sum, count, sum_filter]

theorem sgn_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    sgn (x / y) = sgn x * sgn y := by
  rcases hx.lt_or_gt with a | a <;> rcases hy.lt_or_gt with b | b
  · have h := div_pos_of_neg_of_neg a b
    simp [sgn, a, b, a.not_gt, b.not_gt, h]
  · have h := div_neg_of_neg_of_pos a b
    simp [sgn, a, b, a.not_gt, h, h.not_gt]
  · have h := div_neg_of_pos_of_neg a b
    simp [sgn, a, b, b.not_gt, h, h.not_gt]
  · simp [sgn, a, b, div_pos a b]

/-- At a regular fiber each cluster has total Jacobian sign equal to
the original local degree. The common numerator sign factors out. -/
theorem sum_by_cluster [DecidableEq P] (ω : P → ℝ) (d : P → ℤ) (parent : R → P)
    (J b : R → ℝ) (hj : ∀ q, J q ≠ 0)
    (hs : ∀ q, sgn (b q) = assigned (ω (parent q)) (d (parent q)))
    (hd : ∀ p, d p = ∑ q ∈ univ.filter (fun q => parent q = p), sgn (J q)) :
    ∑ q, sgn (b q / J q) = count ω d := by
  have hb (q : R) : b q ≠ 0 := by
    intro he
    apply assigned_ne (ω (parent q)) (d (parent q))
    rw [← hs q, he]
    simp [sgn]
  rw [count_eq]
  conv_rhs =>
    arg 2
    ext p
    rw [hd p, sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  simp [mul_ite, sgn_div (hb q) (hj q), hs, ← sum_filter, ← hd]

theorem signature_card (c : R → ℝ) (hc : ∀ q, c q ≠ 0) :
    ∑ q, sgn (c q) =
      2 * (Fintype.card {q : R // 0 < c q} : ℤ) - Fintype.card R := by
  have he (q : R) : sgn (c q) = 2 * (if 0 < c q then 1 else 0) - 1 := by
    rcases (hc q).lt_or_gt with h | h <;> simp [sgn, h, h.not_gt]
  simp_rw [he]
  rw [sum_sub_distrib, ← mul_sum, ← sum_filter]
  simp [Fintype.card_subtype]

theorem count_le (ω : P → ℝ) (d : P → ℤ) : count ω d ≤ ∑ p, |d p| := by
  apply sub_le_self
  exact mul_nonneg (by decide) (sum_nonneg fun _ _ => abs_nonneg _)

theorem min_le_mul (k l : ℕ) : min k l ≤ k * l := by
  by_cases h : k = 0
  · simp [h]
  · exact (min_le_right k l).trans (by simpa using Nat.mul_le_mul_right l (show 1 ≤ k by omega))

theorem upper_chain (ω : P → ℝ) (d : P → ℤ) (k l : P → ℕ)
    (hk : ∀ p, |d p| ≤ (k p : ℤ)) (hl : ∀ p, |d p| ≤ (l p : ℤ)) :
    count ω d ≤ ∑ p, |d p| ∧
    (∑ p, |d p|) ≤ ∑ p, ((min (k p) (l p) : ℕ) : ℤ) ∧
    (∑ p, ((min (k p) (l p) : ℕ) : ℤ)) ≤ ∑ p, (k p : ℤ) * l p := by
  refine ⟨count_le ω d, sum_le_sum ?_, sum_le_sum ?_⟩
  · intro p _
    simpa using le_min (hk p) (hl p)
  · intro p _
    exact_mod_cast min_le_mul (k p) (l p)

theorem lift_sum {Z : Type} [Fintype Z] (e : P × Bool ≃ Z)
    (f : P → ℤ) (g : Z → ℤ) (hg : ∀ p i, g (e (p, i)) = f p) :
    ∑ z, g z = 2 * ∑ p, f p := by
  rw [← Equiv.sum_comp e g, Fintype.sum_prod_type, two_mul, ← sum_add_distrib]
  simp [hg, two_mul]

end ForgetDB.Harmonics.Signed
