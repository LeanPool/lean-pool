/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.TrianglePhysicalPlacement
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Triangle Target Code -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

/-- Evaluate a polynomial against the given finite bottom word via its coefficients. -/
def codeEvaluation {N : ℕ} (u : Child N) : Polynomial Bit →ₗ[Bit] Bit :=
  ∑ i : Fin (N + 1), u i • Polynomial.lcoeff Bit i.val

theorem codeEvaluation_apply {N : ℕ} (u : Child N) (p : Polynomial Bit) :
    codeEvaluation u p = ∑ i : Fin (N + 1), u i * p.coeff i.val := by
  simp [codeEvaluation, LinearMap.sum_apply, smul_eq_mul]

theorem codeEvaluation_monomial {N : ℕ} (u : Child N) (i : Fin (N + 1)) :
    codeEvaluation u (Polynomial.X ^ i.val) = u i :=
  by
  rw [codeEvaluation_apply, sum_eq_single i]
  · simp
  · intro j _ hj
    have hj' : j.val ≠ i.val := fun e => hj (Fin.ext e)
    simp [Polynomial.coeff_X_pow, hj']
  · simp

theorem codeEvaluation_sub {N : ℕ} (u v : Child N) (p : Polynomial Bit) :
    codeEvaluation (u - v) p = codeEvaluation u p - codeEvaluation v p := by
  simp only [codeEvaluation_apply, Pi.sub_apply, sub_mul, sum_sub_distrib]

/-- Polynomial whose value is the local target bit in the placed triangle. -/
def targetPolynomial (r : ℕ) : Polynomial Bit :=
  let x : Polynomial Bit := Polynomial.X
  (x ^ r * (x ^ 2 + x + 1) ^ r) * (x + 1) ^ r

/-- The exact target-bit functional of the local codeword, not a proxy coordinate. -/
def codeTargetBit {N : ℕ} (r : ℕ) (u : Child N) : Bit :=
  codeEvaluation u (targetPolynomial r)

theorem codeTargetBit_sub {N : ℕ} (r : ℕ) (u v : Child N) :
    codeTargetBit r (u - v) = codeTargetBit r u - codeTargetBit r v :=
  codeEvaluation_sub _ _ _

theorem exists_rational_codeEvaluation {N : ℕ} (u : Child N) :
    ∃ ell : U1.Chi.RF →ₗ[Bit] Bit,
      ∀ p : Polynomial Bit,
        ell (algebraMap (Polynomial Bit) U1.Chi.RF p) = codeEvaluation u p :=
  by
  let f : Polynomial Bit →ₗ[Bit] U1.Chi.RF :=
    (IsScalarTower.toAlgHom Bit (Polynomial Bit) U1.Chi.RF).toLinearMap
  have hfinj : Function.Injective f := RatFunc.algebraMap_injective _
  let e := LinearEquiv.ofInjective f hfinj
  obtain ⟨ell, he⟩ := LinearMap.exists_extend ((codeEvaluation u).comp e.symm.toLinearMap)
  refine ⟨ell, fun p => ?_⟩
  have h := DFunLike.congr_fun he (e p)
  simpa [e, f, LinearMap.comp_apply] using h

theorem rational_codeWeight_agreement {N : ℕ} (u : Child N) (ell : U1.Chi.RF →ₗ[Bit] Bit)
    (he :
      ∀ p : Polynomial Bit,
        ell (algebraMap (Polynomial Bit) U1.Chi.RF p) = codeEvaluation u p) :
    triangleWeight N (triangleRows (RatFunc.X : U1.Chi.RF) ell.toAddMonoidHom) =
      codeWeight u :=
  by
  unfold codeWeight
  rw [triangleWeight_eq_grid, triangleWeight_eq_grid]
  apply sum_congr rfl
  intro p hp
  rw [triangleRows_agree_decode]
  rw [decode_prefix _ (finitelySupported u) N _ _ ((mem_triangleGrid N p).1 hp)]
  intro i hi
  have h := he ((Polynomial.X : Polynomial Bit) ^ i)
  rw [map_pow, RatFunc.algebraMap_X] at h
  exact
    h.trans
      ((codeEvaluation_monomial u ⟨i, by omega⟩).trans
        (finitelySupported_in _ _ ⟨i, by omega⟩).symm)

/-- Opposite values of the target-bit functional force the actual finite triangle code
distance, for all binary bottom words, by extension to the Laurent label field. -/
theorem codeTargetBit_distance {N : ℕ} (r : ℕ) (hr : 64 ≤ r) (hN : 6 * r ≤ N) (u v : Child N)
    (h : codeTargetBit r u ≠ codeTargetBit r v) :
    ((r : ℝ) / 64) ^ interiorExponent ≤ (codeWeight (u - v) : ℝ) :=
  by
  obtain ⟨ell, he⟩ := exists_rational_codeEvaluation (u - v)
  have hg := he (targetPolynomial r)
  simp only [targetPolynomial, map_mul, map_pow, map_add, map_one, RatFunc.algebraMap_X] at hg
  have hv :
    ell.toAddMonoidHom
        ((((RatFunc.X : U1.Chi.RF) ^ r) * zVar RatFunc.X ^ r) * yVar RatFunc.X ^ r) ≠
      0 :=
    by
    change ell ((((RatFunc.X : U1.Chi.RF) ^ r) * zVar RatFunc.X ^ r) * yVar RatFunc.X ^ r) ≠ 0
    unfold zVar yVar
    rw [hg]
    change codeTargetBit r (u - v) ≠ 0
    rw [codeTargetBit_sub]
    exact sub_ne_zero.mpr h
  have hw := local_target_triangle_weight r N hr hN ell.toAddMonoidHom hv
  rwa [rational_codeWeight_agreement (u - v) ell he] at hw

end
end U1.OpenFace
