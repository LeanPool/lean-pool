/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-! Spectral decay in faithful finite-dimensional matrix coordinates. -/

@[expose] public section

open Filter Matrix NormedSpace
open scoped Topology Matrix MatrixOrder ComplexOrder

namespace C113

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem psd_diagonalized_flow {D : Matrix ι ι ℂ} (hD : D.PosSemidef)
    (x : ι → ℂ) :
    let U := (hD.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
    let lam := hD.isHermitian.eigenvalues
    ∀ t : ℝ, exp (-(t : ℂ) • D) *ᵥ x =
      U *ᵥ (fun i => ((Real.exp (-(t * lam i)) : ℝ) : ℂ) * (Uᴴ *ᵥ x) i) := by
  dsimp only
  set U := (hD.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  set lam := hD.isHermitian.eigenvalues
  have hunit : IsUnit U := Unitary.isUnit_coe
  have hU : U⁻¹ = Uᴴ := by
    exact Matrix.inv_eq_right_inv (by
      simpa only [Unitary.coe_star,
      Matrix.star_eq_conjTranspose, U] using
        Unitary.coe_mul_star_self hD.isHermitian.eigenvectorUnitary)
  have hspec : D = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    simpa only [U, lam, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
      Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hD.isHermitian.spectral_theorem
  intro t
  have hs : -(t : ℂ) • D = U * diagonal (fun i => ((-(t * lam i) : ℝ) : ℂ)) * Uᴴ := by
    rw [hspec, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    congr 3
    funext i
    simp [Complex.ofReal_mul, Complex.ofReal_neg]
  rw [hs, ← hU, Matrix.exp_conj U _ hunit, hU, Matrix.exp_diagonal]
  simp only [← Matrix.mulVec_mulVec]
  congr 1
  funext i
  simp only [Matrix.mulVec_diagonal, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

/-- Every finite positive-semidefinite matrix generates a decaying exponential
whose limit is a kernel vector. The discarded component is in the range of
that matrix, so each invariant linear functional keeps its initial value. -/
theorem psd_exponential_limit {D : Matrix ι ι ℂ} (hD : D.PosSemidef) (x : ι → ℂ) :
    ∃ z w : ι → ℂ, D *ᵥ z = 0 ∧ D *ᵥ w = x - z ∧
      Tendsto (fun t : ℝ => exp (-(t : ℂ) • D) *ᵥ x) atTop (𝓝 z) := by
  let U := (hD.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let lam := hD.isHermitian.eigenvalues
  let y := Uᴴ *ᵥ x
  let y₀ : ι → ℂ := fun i => if lam i = 0 then y i else 0
  let q : ι → ℂ := fun i => if lam i = 0 then 0 else y i / (lam i : ℂ)
  have hUU : U * Uᴴ = 1 := by
    simpa only [Unitary.coe_star,
      Matrix.star_eq_conjTranspose, U] using
      Unitary.coe_mul_star_self hD.isHermitian.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, U] using
      Unitary.coe_star_mul_self hD.isHermitian.eigenvectorUnitary
  have hspec : D = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    simpa only [U, lam, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
      Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hD.isHermitian.spectral_theorem
  have hDU : D * U = U * diagonal (fun i => (lam i : ℂ)) := by
    rw [hspec, Matrix.mul_assoc (U * _) Uᴴ U, hU'U, mul_one]
  have hdiag (u : ι → ℂ) : D *ᵥ (U *ᵥ u) = U *ᵥ (fun i => (lam i : ℂ) * u i) := by
    rw [Matrix.mulVec_mulVec, hDU, ← Matrix.mulVec_mulVec]
    congr 1
    funext i
    exact Matrix.mulVec_diagonal _ _ _
  refine ⟨U *ᵥ y₀, U *ᵥ q, ?_, ?_, ?_⟩
  · rw [hdiag]
    have he : (fun i => (lam i : ℂ) * y₀ i) = 0 := by
      funext i
      by_cases hi : lam i = 0 <;> simp [y₀, hi]
    rw [he, Matrix.mulVec_zero]
  · rw [hdiag]
    have he : (fun i => (lam i : ℂ) * q i) = y - y₀ := by
      funext i
      by_cases hi : lam i = 0
      · simp [q, y₀, hi]
      · have hci : (lam i : ℂ) ≠ 0 := by exact_mod_cast hi
        simp only [q, y₀, hi, ite_false, Pi.sub_apply, sub_zero]
        field_simp
    rw [he, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  · have ht : Tendsto
        (fun t : ℝ => fun i => (Real.exp (-(t * lam i)) : ℂ) * y i)
        atTop (𝓝 y₀) := by
      apply tendsto_pi_nhds.mpr
      intro i
      by_cases hi : lam i = 0
      · simp [y₀, hi]
      · have hp : 0 < lam i := lt_of_le_of_ne (hD.eigenvalues_nonneg i) (Ne.symm hi)
        have hreal : Tendsto (fun t : ℝ => Real.exp (-(t * lam i))) atTop (𝓝 0) :=
          Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hp)
        have hc := (Complex.continuous_ofReal.tendsto 0).comp hreal
        simpa [y₀, hi, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hc.mul_const (y i)
    have hu : Continuous (fun u : ι → ℂ => U *ᵥ u) := by
      unfold Matrix.mulVec dotProduct
      fun_prop
    refine ((hu.tendsto y₀).comp ht).congr (fun t => ?_)
    exact (psd_diagonalized_flow hD x t).symm

end C113

end
