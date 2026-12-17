/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Gaussian.Slice
public import LeanPool.LiebPermanentalDominance.LiebAll.Gaussian.Radial
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! # Nonnegative radial moments under a product of affine tilts -/

public section
namespace Lieb.Gaussian
open MeasureTheory Finset Polynomial Matrix

variable {g : ℝ → ℝ} {ι κ : Type}

theorem Radial.product (hg : Radial g) (s : Finset ι) (P : ι → ℂ[X])
    {c t : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (ht : ∀ i, 0 ≤ t i) (p : ℂ[X]) :
    let f := fun z : ℂ =>
      (∏ i ∈ s, (c i + t i * ‖(P i).eval z‖^2)) * (‖p.eval z‖^2 * g (‖z‖^2))
    Integrable f stdComplexGaussianOne ∧ 0 ≤ ∫ z, f z ∂stdComplexGaussianOne := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simpa using hg.polynomial p
  | @insert i s h ih =>
    let W := fun z : ℂ => ∏ j ∈ s, (c j + t j * ‖(P j).eval z‖^2)
    let A := fun (q : ℂ[X]) (z : ℂ) => W z * (‖q.eval z‖^2 * g (‖z‖^2))
    have he (z : ℂ) : (∏ j ∈ insert i s, (c j + t j * ‖(P j).eval z‖^2)) *
        (‖p.eval z‖^2 * g (‖z‖^2)) = c i * A p z + t i * A (P i * p) z := by
      rw [prod_insert h]
      simp only [A, W, eval_mul, norm_mul]
      ring
    dsimp only
    simp_rw [he]
    have hp : Integrable (fun z => c i * A p z) stdComplexGaussianOne :=
      (ih p).1.const_mul _
    have hi : Integrable (fun z => t i * A (P i * p) z) stdComplexGaussianOne :=
      (ih (P i * p)).1.const_mul _
    refine ⟨hp.add hi, ?_⟩
    rw [integral_add hp hi, integral_const_mul, integral_const_mul]
    exact add_nonneg (mul_nonneg (hc i) (ih p).2) (mul_nonneg (ht i) (ih _).2)

variable [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem Radial.tilt (hg : Radial g) (s : Finset ι) (v : ι → κ → ℂ)
    {c t : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (ht : ∀ i, 0 ≤ t i)
    {w : κ → ℂ} (hw : w ⬝ᵥ star w = 1)
    (hi : Integrable (fun z => (∏ i ∈ s, (c i + t i * ‖v i ⬝ᵥ z‖ ^ 2)) *
      g (‖w ⬝ᵥ z‖ ^ 2)) (stdComplexGaussian κ)) :
    0 ≤ ∫ z, (∏ i ∈ s, (c i + t i * ‖v i ⬝ᵥ z‖^2)) * g (‖w ⬝ᵥ z‖^2)
      ∂stdComplexGaussian κ := by
  have hm := hg.meas
  rw [integral_slice hw (by unfold dotProduct; fun_prop) hi]
  apply integral_nonneg
  intro z
  let P := fun i => C (v i ⬝ᵥ perp w z) + X * C (v i ⬝ᵥ star w)
  have h := (hg.product s P hc ht 1).2
  simpa only [P, eval_one, norm_one, one_pow, one_mul, eval_add, eval_C, eval_mul, eval_X,
    dotProduct_add, dotProduct_smul, smul_eq_mul, perp_dot hw, hw, mul_one, zero_add] using! h

end Lieb.Gaussian
