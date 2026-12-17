/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Bounds.Path
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Averaging the endpoints of the paths

The sum of squared norms factors because the endpoints on either one side
form an injective tuple. The other side has the same norm by Hermitian symmetry.
-/

public section

namespace Lieb.Phase
open Finset
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b N : ℕ} {ζ : ℂ}

theorem retention_pos {u : ℝ} (hu : 0 < u) : 0 < retention u := by
  unfold retention; positivity

theorem prod_tuple {R : Type*} [CommMonoid R] {j : Fin b → ι} (hj : Function.Injective j)
    (a : ι → R) :
    ∏ l, a (j l) = ∏ i, if i ∈ univ.image j then a i else 1 := by
  rw [← prod_filter, show univ.filter (fun i => i ∈ univ.image j) = univ.image j by ext; simp,
    prod_image hj.injOn]

/-- The product of the scalar quadrature weights over the phase coordinates. -/
@[expose] noncomputable def weight (N : ℕ) (y : ι → ℝ) (z : ι → ℂ) :=
  ∏ i, measure N (y i) (z i)

/-- The tuple of powers of the chosen phase root indexed by a grid point. -/
@[expose] noncomputable def grid (ζ : ℂ) (f : ι → Fin N) (i : ι) := ζ ^ (f i).val

theorem tuple_second (hζ : IsPrimitiveRoot ζ N) (hodd : Odd N) (hN : 1 < N)
    (y : ι → ℝ) (hy : ∀ i, 0 < y i) {j : Fin b → ι} (hj : Function.Injective j) :
    ∑ f : ι → Fin N, ‖weight N y (grid ζ f)‖ *
      ∏ l, (‖endpoint (y (j l)) (grid ζ f (j l))‖^2 / y (j l)) =
    (∏ i, (retention (y i))⁻¹) * ∏ l, (2 * retention (y (j l))) := by
  let a := fun i (t : Fin N) => ‖endpoint (y i) (ζ ^ t.val)‖^2 / y i
  let w := fun i (t : Fin N) => ‖measure N (y i) (ζ ^ t.val)‖
  let g := fun i t => w i t * if i ∈ univ.image j then a i t else 1
  have hs (f : ι → Fin N) : ‖weight N y (grid ζ f)‖ *
      ∏ l, (‖endpoint (y (j l)) (grid ζ f (j l))‖^2 / y (j l)) = ∏ i, g i (f i) := by
    rw [weight, norm_prod, prod_tuple hj (fun i => ‖endpoint (y i) (grid ζ f i)‖^2 / y i),
      ← prod_mul_distrib]
    rfl
  simp_rw [hs]
  rw [← Fintype.prod_sum g, prod_tuple hj (fun i => 2 * retention (y i)), ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ univ.image j
  · simp only [g, hi, ite_true, w, a, endpoint_second hζ hodd hN (hy i)]
    have := retention_pos (hy i)
    field_simp
  · simp only [g, hi, ite_false, mul_one, w, variation hζ hN (hy i)]

/-- The endpoint contribution at a prescribed tuple of outer labels. -/
@[expose] noncomputable def outer (A : Fin b → ι → ℂ) (y : ι → ℝ) (z : ι → ℂ)
    (j : Fin b → ι) : ℂ := by
  classical
  exact if Function.Injective j then
    ∏ l, A l (j l) * (endpoint (y (j l)) (z (j l)) / Real.sqrt (y (j l))) else 0

/-- The sum of endpoint contributions over injective outer labelings. -/
@[expose] noncomputable def outerSum (A : Fin b → ι → ℂ) (y : ι → ℝ) : ℝ := by
  classical
  exact ∑ j : Fin b → ι, if Function.Injective j then
    ∏ l, retention (y (j l)) * ‖A l (j l)‖^2 else 0

theorem outer_eq_energy (A : Fin b → ι → ℂ) (y : ι → ℝ) (z : ι → ℂ) :
    energy (outer (fun l i => conj (A l i)) y z) = energy (outer A y z) := by
  unfold energy outer
  refine sum_congr rfl fun j _ => ?_
  split <;> simp [norm_prod]


theorem average_energy (hζ : IsPrimitiveRoot ζ N) (hodd : Odd N) (hN : 1 < N)
    (y : ι → ℝ) (hy : ∀ i, 0 < y i) (A : Fin b → ι → ℂ) :
    ∑ f : ι → Fin N, ‖weight N y (grid ζ f)‖ * energy (outer A y (grid ζ f)) =
      (∏ i, (retention (y i))⁻¹) * 2^b * outerSum A y := by
  classical
  unfold energy outerSum
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : Function.Injective j
  · simp only [outer, hj, ite_true, norm_prod, ← prod_pow, norm_mul, mul_pow, norm_div,
      div_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hy _).le, prod_mul_distrib]
    simp_rw [mul_left_comm _ (∏ l, ‖A l (j l)‖^2) _]
    rw [← mul_sum, tuple_second hζ hodd hN y hy hj, prod_mul_distrib, prod_const,
      card_univ, Fintype.card_fin]
    ring
  · simp [outer, hj]

/-- The complete bound after averaging, before summing the pivot images. -/
theorem average_paths (hζ : IsPrimitiveRoot ζ N) (hodd : Odd N) (hN : 1 < N)
    (y : ι → ℝ) (hy : ∀ i, 0 < y i) (A : Fin b → ι → ℂ)
    {C : Matrix ι ι ℂ} {M : ℝ} (hC : Bounded C (M / 2)) (hm : 0 ≤ M) (k : Fin b → ℕ) :
    ‖∑ f : ι → Fin N, weight N y (grid ζ f) *
      ∑ i, ∑ j, outer A y (grid ζ f) i *
      (∏ l, path C (grid ζ f) (k l) (i l) (j l)) *
      outer (fun l s => conj (A l s)) y (grid ζ f) j‖ ≤
    (∏ i, (retention (y i))⁻¹) * M^(∑ l, (k l + 1)) * outerSum A y := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ f : ι → Fin N, (M^(∑ l, (k l + 1)) / 2^b) *
        (‖weight N y (grid ζ f)‖ * energy (outer A y (grid ζ f))) := by
      refine sum_le_sum fun f _ => ?_
      rw [norm_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (paths_bound hC hm (fun i => phase_norm hζ hN (f i))
        k _ _ (outer_eq_energy A y (grid ζ f))) (norm_nonneg _)
    _ = _ := by
      rw [← mul_sum, average_energy hζ hodd hN y hy A]
      field_simp

end Lieb.Phase
