/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! Parseval estimates for a real bounded map with diagonal coefficients. -/

public section

open scoped InnerProductSpace

namespace C187.PassB

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem HilbertBasis.hasSum_sq_coeff (b : HilbertBasis ι ℝ H) (x : H) :
    HasSum (fun i ↦ ⟪b i, x⟫_ℝ ^ 2) (‖x‖ ^ 2) := by
  simpa only [pow_two, real_inner_comm x, real_inner_self_eq_norm_sq] using
    b.hasSum_inner_mul_inner x x

/-- Only coefficients surviving in the input require a bound on the multiplier. -/
theorem norm_le_of_hilbertBasis_diagonal (b : HilbertBasis ι ℝ H) {x y : H}
    (multiplier : ι → ℝ) {bound : ℝ} (hbound : 0 ≤ bound)
    (hcoeff : ∀ i, ⟪b i, y⟫_ℝ = multiplier i * ⟪b i, x⟫_ℝ)
    (hsupport : ∀ i, ⟪b i, x⟫_ℝ ≠ 0 → |multiplier i| ≤ bound) :
    ‖y‖ ≤ bound * ‖x‖ := by
  have hy := HilbertBasis.hasSum_sq_coeff b y
  have hx := (HilbertBasis.hasSum_sq_coeff b x).mul_left (bound ^ 2)
  have hterm (i : ι) : ⟪b i, y⟫_ℝ ^ 2 ≤ bound ^ 2 * ⟪b i, x⟫_ℝ ^ 2 := by
    rw [hcoeff, mul_pow]
    by_cases hzero : ⟪b i, x⟫_ℝ = 0
    · simp [hzero]
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [← sq_abs (multiplier i)]
      exact (sq_le_sq₀ (abs_nonneg _) hbound).mpr (hsupport i hzero)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hbound (norm_nonneg _))).mp
  rw [mul_pow, ← hy.tsum_eq, ← hx.tsum_eq]
  exact hy.summable.tsum_le_tsum hterm hx.summable

/-- An eigenvector above the norm bound on its orthogonal complement spans
the whole eigenspace in the indicated invariant subspace. -/
theorem eq_smul_of_eigen_of_orthogonal_norm_bound (S : Submodule ℝ H)
    (R : H →L[ℝ] H) {v : H} (hv : v ∈ S) (hn : ‖v‖ = 1)
    {top rest : ℝ} (hrest : 0 ≤ rest) (hlt : rest < top)
    (hev : R v = top • v)
    (horth : ∀ x ∈ S, ⟪v, x⟫_ℝ = 0 → ‖R x‖ ≤ rest * ‖x‖)
    {x : H} (hx : x ∈ S) (hex : R x = top • x) :
    x = ⟪v, x⟫_ℝ • v := by
  let z := x - ⟪v, x⟫_ℝ • v
  have hz : z ∈ S := S.sub_mem hx (S.smul_mem _ hv)
  have hp : ⟪v, z⟫_ℝ = 0 := by
    simp only [z, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hn, one_pow, mul_one, sub_self]
  have hzR : R z = top • z := by
    simp only [z, map_sub, map_smul, hex, hev, smul_sub, smul_smul, mul_comm]
  have hb := horth z hz hp
  rw [hzR, norm_smul, Real.norm_eq_abs, abs_of_pos (hrest.trans_lt hlt)] at hb
  have hz0 : z = 0 := by
    by_contra hne
    exact (not_lt_of_ge hb) (mul_lt_mul_of_pos_right hlt (norm_pos_iff.mpr hne))
  exact sub_eq_zero.mp hz0


/-- Positivity of this residual transfers a shifted inverse norm bound to a
Rayleigh lower bound. Its vanishing gives the rigidity case. -/
theorem shifted_form_residual_le {X : Type*} [AddCommGroup X] [Module ℝ X]
    (A : LinearMap.BilinForm ℝ X) (J : X →ₗ[ℝ] H)
    (hSymm : ∀ x y, A x y = A y x) (x y : X) {k : ℝ} (hk : 0 < k)
    (hsolve : ∀ w, A y w = ⟪J x, J w⟫_ℝ)
    (hbound : ‖J y‖ ≤ k⁻¹ * ‖J x‖) :
    A (x - k • y) (x - k • y) ≤ A x x - k * ‖J x‖ ^ 2 := by
  have hmass : ⟪J x, J y⟫_ℝ ≤ k⁻¹ * ‖J x‖ ^ 2 := by
    calc
      _ ≤ ‖J x‖ * ‖J y‖ := real_inner_le_norm _ _
      _ ≤ ‖J x‖ * (k⁻¹ * ‖J x‖) :=
        mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
      _ = _ := by ring
  have hquad : A (x - k • y) (x - k • y) =
      A x x - 2 * k * ‖J x‖ ^ 2 + k ^ 2 * ⟪J x, J y⟫_ℝ := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, hSymm x y, hsolve, real_inner_self_eq_norm_sq]
    ring
  have hmul : k ^ 2 * (k⁻¹ * ‖J x‖ ^ 2) = k * ‖J x‖ ^ 2 := by
    field_simp
  rw [hquad]
  linarith only [mul_le_mul_of_nonneg_left hmass (sq_nonneg k), hmul]

/-- A strictly positive mass term gives equality rigidity for the Rayleigh bound
transferred from the weak inverse. -/
theorem shifted_form_bound_of_inverse_bound {X : Type*} [AddCommGroup X] [Module ℝ X]
    (A : LinearMap.BilinForm ℝ X) (J : X →ₗ[ℝ] H)
    (hSymm : ∀ a b, A a b = A b a) {shift : ℝ} (hshift : 0 < shift)
    (hPos : ∀ a, shift * ‖J a‖ ^ 2 ≤ A a a)
    (x y : X) {k : ℝ} (hk : 0 < k)
    (hsolve : ∀ w, A y w = ⟪J x, J w⟫_ℝ)
    (hbound : ‖J y‖ ≤ k⁻¹ * ‖J x‖) :
    k * ‖J x‖ ^ 2 ≤ A x x ∧
      (A x x = k * ‖J x‖ ^ 2 → J y = k⁻¹ • J x) := by
  have hres := (hPos (x - k • y)).trans (shifted_form_residual_le A J hSymm x y hk hsolve hbound)
  have hn := mul_nonneg hshift.le (sq_nonneg ‖J (x - k • y)‖)
  refine ⟨by linarith only [hres, hn], fun heq ↦ ?_⟩
  have hnorm : shift * ‖J (x - k • y)‖ ^ 2 = 0 := by linarith only [hres, hn, heq]
  have hz : J (x - k • y) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hnorm).resolve_left hshift.ne'))
  rw [map_sub, map_smul] at hz
  have hEq := sub_eq_zero.mp hz
  calc
    J y = k⁻¹ • (k • J y) := by rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
    _ = k⁻¹ • J x := congrArg (k⁻¹ • ·) hEq.symm

end C187.PassB

end
