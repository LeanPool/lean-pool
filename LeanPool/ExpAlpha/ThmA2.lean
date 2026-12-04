/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.TypeStar
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Theorem A, part 2: multiset lemmas (norm identity, grouping by value, product bound).
-/

@[expose] public section

open Polynomial

namespace ExpAlpha

/-- `∏ (q u - p) = ∑_k q^k (-p)^(d-k) e_k(u)` -/
theorem prod_linear_eq_sum_esymm (U : Multiset ℂ) (q p : ℂ) :
    (U.map (fun u => q * u - p)).prod
      = ∑ k ∈ Finset.range (Multiset.card U + 1),
          q ^ k * (-p) ^ (Multiset.card U - k) * U.esymm k := by
  classical
  have h := Multiset.prod_X_add_C_eq_sum_esymm (U.map (fun u => q * u))
  have key : Polynomial.eval (-p)
        ((U.map (fun u => q * u)).map (fun r => (X : ℂ[X]) + C r)).prod
      = (U.map (fun u => q * u - p)).prod := by
    rw [Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro u _
    simp only [Function.comp_apply, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    ring
  rw [← key, h, Polynomial.eval_finsetSum, Multiset.card_map]
  apply Finset.sum_congr rfl
  intro k _
  have e2 : (U.map (fun u => q * u)).esymm k = q ^ k * U.esymm k :=
    (Multiset.pow_smul_esymm q k U).symm
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, e2]
  ring

/-- product bound -/
theorem norm_multiset_prod_le (m : Multiset ℂ) (B : ℝ) (hB : 0 ≤ B) :
    (∀ a ∈ m, ‖a‖ ≤ B) → ‖m.prod‖ ≤ B ^ (Multiset.card m) := by
  classical
  refine Multiset.induction_on m ?_ ?_
  · intro _
    simp
  · intro a s ih h
    rw [Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
    exact mul_le_mul (h a (Multiset.mem_cons_self a s))
      (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))) (norm_nonneg _) hB

open Classical in
/-- grouping a sum over a multiset by value -/
theorem sum_map_eq_sum_count {K : Type*} (M : Multiset K) (BK : Finset K)
    (hM : ∀ x ∈ M, x ∈ BK) (g : K → ℂ) :
    (M.map g).sum = ∑ β : BK, (Multiset.count (β : K) M : ℂ) * g β := by
  classical
  have hsub : M.toFinset ⊆ BK := fun x hx => hM x (Multiset.mem_toFinset.mp hx)
  rw [Finset.sum_multiset_map_count,
    Finset.sum_subset hsub (fun x _ hx => by
      rw [Multiset.count_eq_zero_of_notMem (fun h => hx (Multiset.mem_toFinset.mpr h)),
        zero_smul]),
    ← Finset.sum_coe_sort BK]
  apply Finset.sum_congr rfl
  intro β _
  rw [nsmul_eq_mul]

open Classical in
theorem sum_count_eq_card {K : Type*} (M : Multiset K) (BK : Finset K)
    (hM : ∀ x ∈ M, x ∈ BK) : ∑ β : BK, Multiset.count (β : K) M = Multiset.card M := by
  classical
  have hsub : M.toFinset ⊆ BK := fun x hx => hM x (Multiset.mem_toFinset.mp hx)
  rw [Finset.sum_coe_sort BK (fun β => Multiset.count β M), ← Multiset.toFinset_sum_count_eq M]
  symm
  apply Finset.sum_subset hsub
  intro x _ hx
  exact Multiset.count_eq_zero_of_notMem (fun h => hx (Multiset.mem_toFinset.mpr h))

/-- for a rational `r` whose denominator divides `N`, `N r` is an integer -/
theorem exists_int_eq_mul_rat (r : ℚ) (N : ℕ) (h : r.den ∣ N) : ∃ m : ℤ, (m : ℚ) = (N : ℚ) * r := by
  classical
  obtain ⟨c, hc⟩ := h
  refine ⟨r.num * (c : ℤ), ?_⟩
  have hd : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hr : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  rw [hc]
  push_cast
  rw [hr]
  field_simp
  rw [Rat.num_div_den]
  ring

/-- the measure for `n ≥ 1` in the trivial case `n = 1` -/
theorem measure_one (θ : Fin 1 → ℂ) (hθ0 : θ 0 ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Fin 1 → ℤ, x ≠ 0 → ∀ X : ℝ, 1 ≤ X → (∀ i, |(x i : ℝ)| ≤ X) →
      C * X ^ (-(((1 : ℕ) : ℝ) - 1 + ε)) ≤ ‖∑ i, (x i : ℂ) * θ i‖ := by
  classical
  refine ⟨‖θ 0‖, norm_pos_iff.mpr hθ0, ?_⟩
  intro x hx X hX1 _
  have hx0 : x 0 ≠ 0 := by
    intro h
    apply hx
    funext i
    rw [Fin.eq_zero i]
    exact h
  have h1 : (1 : ℝ) ≤ |((x 0 : ℤ) : ℝ)| := by
    have h : (1 : ℤ) ≤ |x 0| := Int.one_le_abs hx0
    have h' : ((1 : ℤ) : ℝ) ≤ ((|x 0| : ℤ) : ℝ) := Int.cast_le.mpr h
    rw [Int.cast_abs] at h'
    simpa using h'
  have hpow : X ^ (-(((1 : ℕ) : ℝ) - 1 + ε)) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos hX1
    simp
    linarith
  rw [Fin.sum_univ_one, norm_mul, Complex.norm_intCast]
  calc ‖θ 0‖ * X ^ (-(((1 : ℕ) : ℝ) - 1 + ε)) ≤ ‖θ 0‖ * 1 :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = 1 * ‖θ 0‖ := by ring
    _ ≤ |((x 0 : ℤ) : ℝ)| * ‖θ 0‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

end ExpAlpha
