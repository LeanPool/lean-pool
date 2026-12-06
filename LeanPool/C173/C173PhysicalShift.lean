/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173CollectiveCommutator
public import LeanPool.C173.C173ScalarExtractor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Polynomial shifted derivatives for the original, untransformed C173 generator. -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MvPolynomial C173CollectiveCommutator

namespace C173PhysicalShift

variable {ι : Type*}

open C173.ScalarExtractor (coupling force transformedPotential)

/-- The physical-core representative of one transformed coordinate derivative. -/
def shiftedDerivative (T : ℝ) (F : ι → Poly ι) (i : ι) : Op ι :=
  (pderiv i : Derivation ℝ (Poly ι) (Poly ι)).toLinearMap -
    mulOp (C ((2 * T)⁻¹) * F i)

/-- The sum of squares of the shifted derivatives. -/
def shiftedLaplacian [Fintype ι] (T : ℝ) (F : ι → Poly ι) : Op ι :=
  ∑ i, (shiftedDerivative T F i).comp (shiftedDerivative T F i)

/-- Pointwise expansion showing the required negative sign. -/
theorem shiftedDerivative_apply (T : ℝ) (F : ι → Poly ι) (i : ι) (p : Poly ι) :
    shiftedDerivative T F i p = pderiv i p - (C ((2 * T)⁻¹) * F i) * p := rfl

/-- A shifted derivative differentiates scalar polynomial factors by the ordinary derivative. -/
theorem shiftedDerivative_product (T : ℝ) (F : ι → Poly ι) (i : ι) (f p : Poly ι) :
    shiftedDerivative T F i (f * p) = pderiv i f * p + f * shiftedDerivative T F i p := by
  simp only [shiftedDerivative_apply, pderiv_mul]
  ring

/-- A symmetric force Jacobian gives commuting shifted derivatives. -/
theorem shiftedDerivative_commute_of_jacobian (T : ℝ) (F : ι → Poly ι)
    (hF : ∀ i j, pderiv i (F j) = pderiv j (F i)) (i j : ι) :
    (shiftedDerivative T F i).comp (shiftedDerivative T F j) =
      (shiftedDerivative T F j).comp (shiftedDerivative T F i) := by
  apply LinearMap.ext
  intro p
  simp only [LinearMap.comp_apply, shiftedDerivative_apply, map_sub, pderiv_mul,
    pderiv_C, pderiv_comm i j p, hF i j]
  ring

variable [Fintype ι]

private theorem forcePartial [DecidableEq ι] (K : ι → ι → ℝ) (g h : ι → ℝ) (i j : ι) :
    pderiv i (force K g h j) = C (K j i) +
      (if j = i then C (3 * g j) * X j ^ 2 else 0) := by
  have hc : pderiv i (coupling K j) = C (K j i) := by
    simp [coupling, map_sum, pderiv_X, Pi.single_apply]
  simp only [force, map_add, hc, pderiv_C_mul, pderiv_pow, Nat.cast_ofNat,
    Nat.reduceSub, pderiv_X, Pi.single_apply, pderiv_C, add_zero]
  split
  · simp_all only [mul_one, map_mul, map_ofNat]
    ring
  · simp_all only [mul_zero, add_zero]

/-- The exact C173 shifted derivatives commute for the printed symmetric matrix. -/
theorem shiftedDerivative_commute (T : ℝ) (K : ι → ι → ℝ) (g h : ι → ℝ)
    (hK : ∀ i j, K i j = K j i) (i j : ι) :
    (shiftedDerivative T (force K g h) i).comp (shiftedDerivative T (force K g h) j) =
      (shiftedDerivative T (force K g h) j).comp (shiftedDerivative T (force K g h) i) := by
  apply shiftedDerivative_commute_of_jacobian
  intro a b
  classical
  by_cases hab : a = b
  · subst b; rfl
  · rw [forcePartial, forcePartial, ite_eq_right (Ne.symm hab), ite_eq_right hab, hK a b]

omit [Fintype ι] in
private theorem local_shifted_square (T : ℝ) (hT : T ≠ 0) (F : ι → Poly ι)
    (i : ι) (p : Poly ι) :
    (-T) • shiftedDerivative T F i (shiftedDerivative T F i p) +
      (C ((4 * T)⁻¹) * (F i) ^ 2 - C ((2 : ℝ)⁻¹) * pderiv i (F i)) * p =
    (-T) • pderiv i (pderiv i p) + F i * pderiv i p := by
  have ha : 2 * T * (2 * T)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero (by norm_num) hT)
  have hb : -T * ((2 * T)⁻¹) ^ 2 + (4 * T)⁻¹ = 0 := by
    field_simp [hT]
    ring
  have hc : T * (2 * T)⁻¹ - (2 : ℝ)⁻¹ = 0 := by
    field_simp [hT]
    ring
  calc
    _ = (-T) • pderiv i (pderiv i p) +
        C (2 * T * (2 * T)⁻¹) * (F i * pderiv i p) +
        C (-T * ((2 * T)⁻¹) ^ 2 + (4 * T)⁻¹) * ((F i) ^ 2 * p) +
        C (T * (2 * T)⁻¹ - (2 : ℝ)⁻¹) * (pderiv i (F i) * p) := by
      simp only [shiftedDerivative_apply, map_sub, pderiv_mul, pderiv_C,
        Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, map_add, map_pow,
        map_neg, map_ofNat]
      ring
    _ = _ := by rw [ha, hb, hc]; simp

private theorem potential_is_local_sum (T : ℝ) (K : ι → ι → ℝ) (g h : ι → ℝ) :
    transformedPotential T K g h =
      ∑ i, (C ((4 * T)⁻¹) * (force K g h i) ^ 2 -
        C ((2 : ℝ)⁻¹) * pderiv i (force K g h i)) := by
  classical
  have hdiag (i : ι) : pderiv i (force K g h i) = C (K i i) + C (3 * g i) * X i ^ 2 := by
    simpa using forcePartial K g h i i
  simp only [transformedPotential, hdiag, map_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

/-- The original operator equals the shifted kinetic term plus the exact printed potential.
This is a polynomial-operator identity and does not use a change of analytic domain. -/
theorem physicalOp_shifted (T : ℝ) (hT : T ≠ 0) (K : ι → ι → ℝ) (g h : ι → ℝ) :
    physicalOp T (force K g h) =
      (-T) • shiftedLaplacian T (force K g h) + mulOp (transformedPotential T K g h) := by
  apply LinearMap.ext
  intro p
  change (-T) • laplacian p + firstOrder (force K g h) p =
    (-T) • shiftedLaplacian T (force K g h) p + transformedPotential T K g h * p
  rw [potential_is_local_sum, Finset.sum_mul]
  simp only [laplacian, firstOrder, shiftedLaplacian, LinearMap.sum_apply, LinearMap.comp_apply,
    Derivation.coeFn_coe, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (local_shifted_square T hT (force K g h) i p).symm

end C173PhysicalShift
