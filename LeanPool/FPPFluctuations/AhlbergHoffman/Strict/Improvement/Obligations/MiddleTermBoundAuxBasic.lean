/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Helpers for `middleTerm_bound`: the finite sums and the phase average

Source: Part V, Section 9.4.

* `sum_ite_le_ite`: for `Z_i` real, the sum of `Z_i⁺ 1{Z_i > M}` over a finite set is at most `K 1{K
> M}` with
  `K = ∑ Z_i⁺` (if some term exceeds `M`, then so does `K`).
* `sum_Ico_split`: the sum of `Z_i⁺ 1{Z_i > M}` over `[t, u)` is at most the two end terms `K_t
1{K_t > M}`,
  `K_u 1{K_u > M}` (the indices within `R` of an end) plus the interior sum `∑_{t + R < i < u - R}
  Z_i⁺`.
* `phase_average_le`: the phase average of a bound of the form `e + e + ∑_c μ_{a,c} K`.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace AhlbergHoffman.Strict.Improvement.MiddleTermBoundAux

/-- The sum of `Z_i⁺ 1{Z_i > M}` over a finite set is at most `K 1{K > M}` for `K = ∑ Z_i⁺`. -/
theorem sum_ite_le_ite (s : Finset ℤ) (Z : ℤ → ℝ) (M : ℝ) :
    ∑ i ∈ s, (if M < Z i then max (Z i) 0 else 0) ≤
      if M < ∑ i ∈ s, max (Z i) 0 then ∑ i ∈ s, max (Z i) 0 else 0 := by
  by_cases h : ∃ i ∈ s, M < Z i
  · obtain ⟨i, hi, hMi⟩ := h
    have h1 : max (Z i) 0 ≤ ∑ j ∈ s, max (Z j) 0 :=
      Finset.single_le_sum (f := fun j => max (Z j) 0) (fun j _ => le_max_right _ _) hi
    have h2 : M < ∑ j ∈ s, max (Z j) 0 := lt_of_lt_of_le (lt_of_lt_of_le hMi (le_max_left _ _)) h1
    simp only [h2, ↓reduceIte]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · exact le_rfl
    · exact le_max_right _ _
  · simp only [not_exists, not_and, not_lt] at h
    have h0 : ∑ i ∈ s, (if M < Z i then max (Z i) 0 else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [not_lt.2 (h i hi)]
    rw [h0]
    split_ifs
    · exact Finset.sum_nonneg fun j _ => le_max_right _ _
    · exact le_rfl

/-- The union bound for sums of nonnegative terms. -/
theorem sum_union_le_add {s t : Finset ℤ} {a : ℤ → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∑ i ∈ s ∪ t, a i ≤ ∑ i ∈ s, a i + ∑ i ∈ t, a i := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := a)
  have h' : 0 ≤ ∑ i ∈ s ∩ t, a i := Finset.sum_nonneg fun i _ => ha i
  linarith

/-- The sum over `[t, u)` of `Z_i⁺ 1{Z_i > M}` is at most the two end terms (the indices within `R`
of an end) plus the
interior sum over the indices at distance more than `R` from both ends. -/
theorem sum_Ico_split (Z : ℤ → ℝ) {R : ℤ} (hR : 0 ≤ R) (t u : ℤ) (M : ℝ) :
    ∑ i ∈ Finset.Ico t u, (if M < Z i then max (Z i) 0 else 0) ≤
      (if M < ∑ i ∈ Finset.Icc (t - R) (t + R), max (Z i) 0 then
          ∑ i ∈ Finset.Icc (t - R) (t + R), max (Z i) 0 else 0) +
        (if M < ∑ i ∈ Finset.Icc (u - R) (u + R), max (Z i) 0 then
          ∑ i ∈ Finset.Icc (u - R) (u + R), max (Z i) 0 else 0) +
        ∑ i ∈ Finset.Ioo (t + R) (u - R), max (Z i) 0 := by
  set a : ℤ → ℝ := fun i => if M < Z i then max (Z i) 0 else 0 with ha_def
  have ha0 : ∀ i, 0 ≤ a i := fun i => by
    simp only [ha_def]; split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  have ha1 : ∀ i, a i ≤ max (Z i) 0 := fun i => by
    simp only [ha_def]; split_ifs
    · exact le_rfl
    · exact le_max_right _ _
  have hsub : Finset.Ico t u ⊆ (Finset.Icc (t - R) (t + R) ∪ Finset.Icc (u - R) (u + R)) ∪
      Finset.Ioo (t + R) (u - R) := by
    intro i hi
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioo] at hi ⊢
    omega
  have e1 := sum_ite_le_ite (Finset.Icc (t - R) (t + R)) Z M
  have e2 := sum_ite_le_ite (Finset.Icc (u - R) (u + R)) Z M
  calc ∑ i ∈ Finset.Ico t u, a i
      ≤ ∑ i ∈ (Finset.Icc (t - R) (t + R) ∪ Finset.Icc (u - R) (u + R)) ∪ Finset.Ioo (t + R) (u -
      R), a i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => ha0 i
    _ ≤ ∑ i ∈ Finset.Icc (t - R) (t + R) ∪ Finset.Icc (u - R) (u + R), a i +
          ∑ i ∈ Finset.Ioo (t + R) (u - R), a i := sum_union_le_add ha0
    _ ≤ (∑ i ∈ Finset.Icc (t - R) (t + R), a i + ∑ i ∈ Finset.Icc (u - R) (u + R), a i) +
          ∑ i ∈ Finset.Ioo (t + R) (u - R), a i :=
        add_le_add_left (sum_union_le_add ha0) _
    _ ≤ _ := add_le_add (add_le_add e1 e2) (Finset.sum_le_sum fun i _ => ha1 i)

/-- The phase average of a bound `e + e + ∑_c μ_{a,c} K`, if the phase average of each `μ_{·,c}` is
at most `τ`.
-/
theorem phase_average_le {q : ℕ} (hq : 0 < q) (I : ℕ → ℝ≥0∞) (e K τ : ℝ≥0∞) (μ : ℕ → Fin 4 → ℝ≥0∞)
    (hI : ∀ a < q, I a ≤ e + e + ∑ c, μ a c * K)
    (hμ : ∀ c, (q : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.range q, μ a c ≤ τ) :
    (q : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.range q, I a ≤ e + e + ∑ _c : Fin 4, τ * K := by
  have hq0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq.ne'
  have hqt : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  calc (q : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.range q, I a
      ≤ (q : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.range q, (e + e + ∑ c, μ a c * K) := by
        gcongr with a ha
        exact hI a (Finset.mem_range.1 ha)
    _ = (q : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.range q, (e + e) +
          (q : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.range q, ∑ c, μ a c * K := by
        rw [Finset.sum_add_distrib, mul_add]
    _ = (e + e) + ∑ c : Fin 4, ((q : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.range q, μ a c) * K := by
        congr 1
        · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            ENNReal.inv_mul_cancel hq0 hqt, one_mul]
        · rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Finset.sum_mul, mul_assoc]
    _ ≤ (e + e) + ∑ _c : Fin 4, τ * K := by
        gcongr with c
        exact hμ c

end AhlbergHoffman.Strict.Improvement.MiddleTermBoundAux
