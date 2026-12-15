/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Gaussian.Hermite

/-!
# The Gaussian Poincaré inequality

Functions on Gaussian space `ℝ^ι` are written in the normalized Hermite basis,
`f = ∑_{α ∈ A} a_α H_α` (`SoS.Gaussian.hermiteMv`), for a finite set `A` of multi-indices, and
`E_g` is the Gaussian expectation (`SoS.Gaussian.expect`).

* **The Gaussian Poincaré inequality, at every level** (`SoS.Derives.gaussian_poincare`): for
  multi-indices of degree at most `D`, indeterminate coefficients `a_α = X α`, and every `k`,
  `k ∑_{|α| ≥ k} a_α² ≤ E_g[‖∇f(g)‖²]`: from no hypotheses (`q = 0`), in degree `2` and size
  `|A| D`. At `k = 1` it is `Var_g[f] ≤ E_g[‖∇f(g)‖²]`, as `Var_g[f] = ∑_{α ≠ 0} a_α²`
  (`SoS.Gaussian.expect_sum_C_mul_hermiteMv_sq_sub_sq`).
* `SoS.Gaussian.expect_sum_pderiv_sq`: `E_g[‖∇f(g)‖²] = ∑_α |α| a_α²`, for coefficients in any
  `ℝ`-algebra.

**Proof.** By `∂_c H_α = √(α_c) H_{α - e_c}` (`SoS.Gaussian.pderiv_hermiteMv`) and
orthonormality, and since `α - e_c = β - e_c` with `α_c, β_c ≥ 1` forces `α = β`,
`E_g[(∂_c f)²] = ∑_α α_c a_α²`. The difference is then `∑_α (|α| - k [|α| ≥ k]) a_α²`, with
coefficients in `[0, D]`.

## References

* [H. Chernoff, *A note on an inequality involving the normal distribution*][Che81]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODo14]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace Gaussian

variable {ι : Type*}

/-! ### The gradient in the Hermite basis -/

section Expect

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- `∂_c f = ∑_α √(α_c) a_α H_{α - e_c}` for `f = ∑_{α ∈ A} a_α H_α`. -/
private theorem pderiv_sum_C_mul_hermiteMv (A : Finset (ι →₀ ℕ)) (a : (ι →₀ ℕ) → R) (c : ι) :
    pderiv c (∑ α ∈ A, C (a α) * (hermiteMv α).map (algebraMap ℝ R)) =
      ∑ α ∈ A, C (algebraMap ℝ R √(α c : ℝ) * a α) *
        (hermiteMv (α - Finsupp.single c 1)).map (algebraMap ℝ R) := by
  rw [map_sum]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [pderiv_C_mul, pderiv_map, pderiv_hermiteMv, map_mul, map_C, ← mul_assoc, ← C_mul,
    mul_comm (a α)]

/-- `E_g[(∂_c f(g))²] = ∑_α α_c a_α²` for `f = ∑_{α ∈ A} a_α H_α`. -/
private theorem expect_pderiv_sq (A : Finset (ι →₀ ℕ)) (a : (ι →₀ ℕ) → R) (c : ι) :
    expect (pderiv c (∑ α ∈ A, C (a α) * (hermiteMv α).map (algebraMap ℝ R)) ^ 2) =
      ∑ α ∈ A, (α c : R) * a α ^ 2 := by
  classical
  rw [pderiv_sum_C_mul_hermiteMv, sq, expect_sum_C_mul_hermiteMv_mul_sum]
  refine sum_congr rfl fun α hα ↦ ?_
  rw [sum_eq_single_of_mem α hα, ite_eq_left rfl]
  · rw [mul_mul_mul_comm, ← map_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), map_natCast, sq]
  · intro β _ hβα
    rw [ite_eq_right_iff]
    intro h
    by_cases hα0 : α c = 0
    · simp [hα0]
    by_cases hβ0 : β c = 0
    · simp [hβ0]
    exact absurd (tsub_inj_left (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hα0))
      (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hβ0)) h).symm hβα

/-- The gradient in the Hermite basis: `E_g[‖∇f(g)‖²] = ∑_α |α| a_α²` for
`f = ∑_{α ∈ A} a_α H_α`. -/
theorem expect_sum_pderiv_sq [Fintype ι] (A : Finset (ι →₀ ℕ)) (a : (ι →₀ ℕ) → R) :
    expect (∑ c, pderiv c (∑ α ∈ A, C (a α) * (hermiteMv α).map (algebraMap ℝ R)) ^ 2) =
      ∑ α ∈ A, (α.degree : R) * a α ^ 2 := by
  rw [expect_sum]
  simp only [expect_pderiv_sq]
  rw [sum_comm]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [← sum_mul, ← Nat.cast_sum, ← Finsupp.degree_eq_sum]

end Expect

end Gaussian

/-! ### The Poincaré inequality -/

namespace Derives

variable {ι : Type*} [Fintype ι]

/-- **The Gaussian Poincaré inequality, at every level**: for a finite set `A` of multi-indices of
degree at most `D`, `f = ∑_{α ∈ A} a_α H_α` on `ℝ^ι` with indeterminate Hermite coefficients
`a_α = X α`, and every `k`, `k ∑_{|α| ≥ k} a_α² ≤ E_g[‖∇f(g)‖²]`: from no hypotheses, in degree
`2` and size `|A| D`. At `k = 1` it is `Var_g[f] ≤ E_g[‖∇f(g)‖²]`.

No SoS source found; classical [Che81] (one variable, by the Hermite expansion); at every level, see
[ODo14, Exercise 11.13]. -/
theorem gaussian_poincare {A : Finset (ι →₀ ℕ)} {D : ℕ} (hA : ∀ α ∈ A, α.degree ≤ D) (k : ℕ) :
    Derives (∅ : System (ι →₀ ℕ)) 2 0 (A.card * D)
      (Gaussian.expect (∑ c, pderiv c (∑ α ∈ A, MvPolynomial.C (X α) *
          (Gaussian.hermiteMv α).map (algebraMap ℝ (MvPolynomial (ι →₀ ℕ) ℝ))) ^ 2) -
        C (k : ℝ) * ∑ α ∈ A with k ≤ α.degree, X α ^ 2) := by
  set w : (ι →₀ ℕ) → ℝ := fun α ↦ α.degree - if k ≤ α.degree then (k : ℝ) else 0
  have hw : ∀ α ∈ A, 0 ≤ w α ∧ w α ≤ D := fun α hα ↦ by
    have hD : (α.degree : ℝ) ≤ D := by exact_mod_cast hA α hα
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [w]
    split_ifs with h
    · have : (k : ℝ) ≤ α.degree := by exact_mod_cast h
      constructor <;> linarith
    · constructor <;> linarith [(Nat.cast_nonneg α.degree : (0 : ℝ) ≤ α.degree)]
  have e : Gaussian.expect (∑ c, pderiv c (∑ α ∈ A, MvPolynomial.C (X α) *
        (Gaussian.hermiteMv α).map (algebraMap ℝ (MvPolynomial (ι →₀ ℕ) ℝ))) ^ 2) -
      C (k : ℝ) * ∑ α ∈ A with k ≤ α.degree, X α ^ 2 = ∑ α ∈ A, C (w α) * X α ^ 2 := by
    rw [Gaussian.expect_sum_pderiv_sq, mul_sum, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun α _ ↦ ?_
    simp only [w]
    split_ifs
    · simp only [map_sub, map_natCast]
      ring
    · simp only [map_natCast, sub_zero]
  rw [e]
  refine of_isSumSq ∅ (IsSumSq.sum fun α hα ↦ isSumSq_C_mul (hw α hα).1 (IsSumSq.sq _)) ?_ ?_
  · exact totalDegree_finsetSum_le fun α _ ↦
      (totalDegree_C_mul_le _ _).trans (totalDegree_X_pow _ _).le
  · refine coeffNorm1_sum_le_card_mul _ _ fun α hα ↦ ?_
    rw [coeffNorm1_C_mul, coeffNorm1_X_pow, mul_one, abs_of_nonneg (hw α hα).1]
    exact (hw α hα).2

end Derives

end SoS
