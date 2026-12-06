/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173ForceProjectors
public import LeanPool.C173.C173PhysicalShift
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic.Ring

/-! The Appendix A5 words in the actual polynomial diffusion operator. -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MvPolynomial C173CollectiveCommutator C173EulerProjectors C173PhysicalShift

namespace C173PhysicalProjectors

variable {ι : Type*}
open C173.ScalarExtractor (force transformedPotential)

private def multiplierMap : Poly ι →ₗ[ℝ] Op ι where
  toFun := mulOp
  map_add' f g := by
    apply LinearMap.ext
    intro p
    exact add_mul f g p
  map_smul' r f := by
    apply LinearMap.ext
    intro p
    change (r • f) * p = r • (f * p)
    rw [Algebra.smul_def, Algebra.smul_def, mul_assoc]

private theorem aeval_on_multiplier (A : Module.End ℝ (Op ι)) (B : Op ι)
    (h : Function.Semiconj (mulOp : Poly ι → Op ι) B A)
    (q : Polynomial ℝ) (f : Poly ι) :
    Polynomial.aeval A q (mulOp f) = mulOp (Polynomial.aeval B q f) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, hp, hq]
    exact (multiplierMap.map_add _ _).symm
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply,
      pow_apply_eq_iterate]
    rw [← h.iterate_right n f]
    exact (multiplierMap.map_smul _ _).symm

private theorem ad_smul_add_id (r s : ℝ) (A P : Op ι) :
    ad (r • A + s • LinearMap.id) P = r • comm A P := by
  apply LinearMap.ext
  intro f
  change (r • A (P f) + s • P f) - P (r • A f + s • f) = r • (A (P f) - P (A f))
  rw [map_add, map_smul, map_smul, smul_sub]
  abel

private theorem ordinary_euler_comm (f : Poly ι) :
    comm euler.toLinearMap (mulOp f) = mulOp (euler f) := by
  apply LinearMap.ext
  intro p
  change euler (f * p) - f * euler p = euler f * p
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

variable [Fintype ι]

/-- The sum of the coordinate multipliers times their respective shifted derivatives. -/
def shiftedEuler (T : ℝ) (F : ι → Poly ι) : Op ι :=
  ∑ i, (mulOp (X i)).comp (shiftedDerivative T F i)

private theorem shiftedEuler_apply (T : ℝ) (F : ι → Poly ι) (p : Poly ι) :
    shiftedEuler T F p = ∑ i, X i * shiftedDerivative T F i p := by
  simp only [shiftedEuler, LinearMap.sum_apply, LinearMap.comp_apply]
  rfl

private theorem shiftedEuler_multiplier (T : ℝ) (F : ι → Poly ι) (f : Poly ι) :
    comm (shiftedEuler T F) (mulOp f) = mulOp (euler f) := by
  apply LinearMap.ext
  intro p
  change shiftedEuler T F (f * p) - f * shiftedEuler T F p = euler f * p
  rw [euler_apply]
  simp only [shiftedEuler_apply, shiftedDerivative_product, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem shiftedEuler_derivative (T : ℝ) (K : ι → ι → ℝ) (g h : ι → ℝ)
    (hK : ∀ i j, K i j = K j i) (j : ι) (p : Poly ι) :
    shiftedEuler T (force K g h) (shiftedDerivative T (force K g h) j p) =
      shiftedDerivative T (force K g h) j (shiftedEuler T (force K g h) p) -
        shiftedDerivative T (force K g h) j p := by
  let D := shiftedDerivative T (force K g h)
  have hcomm (i) : D j (D i p) = D i (D j p) :=
    LinearMap.congr_fun (shiftedDerivative_commute T K g h hK j i) p
  have hdiag : (∑ i, pderiv j (X i) * D i p) = D j p := by
    classical
    simp [pderiv_X, Pi.single_apply]
  change shiftedEuler T (force K g h) (D j p) = D j (shiftedEuler T (force K g h) p) - D j p
  rw [shiftedEuler_apply, shiftedEuler_apply]
  change _ = shiftedDerivative T (force K g h) j (∑ i, X i * D i p) - D j p
  simp only [map_sum, shiftedDerivative_product, Finset.sum_add_distrib]
  change (∑ i, X i * D i (D j p)) =
    ((∑ i, pderiv j (X i) * D i p) + ∑ i, X i * D j (D i p)) - D j p
  rw [hdiag]
  simp only [hcomm]
  abel

private theorem shiftedEuler_laplacian (T : ℝ) (K : ι → ι → ℝ) (g h : ι → ℝ)
    (hK : ∀ i j, K i j = K j i) :
    comm (shiftedEuler T (force K g h)) (shiftedLaplacian T (force K g h)) =
      (-2 : ℝ) • shiftedLaplacian T (force K g h) := by
  apply LinearMap.ext
  intro p
  let F := force K g h
  change shiftedEuler T F (shiftedLaplacian T F p) -
    shiftedLaplacian T F (shiftedEuler T F p) = (-2 : ℝ) • shiftedLaplacian T F p
  simp only [shiftedLaplacian, LinearMap.sum_apply, LinearMap.comp_apply,
    map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change shiftedEuler T (force K g h)
        (shiftedDerivative T (force K g h) i (shiftedDerivative T (force K g h) i p)) - _ = _
  rw [shiftedEuler_derivative T K g h hK i, shiftedEuler_derivative T K g h hK i p, map_sub]
  rw [show (-2 : ℝ) = -(1 + 1) by norm_num, neg_smul, add_smul, one_smul]
  abel

/-- The unweighted radial quadratic for the physical Euler commutator. -/
def radius : Poly ι := weightedQuadratic fun _ => 1

private theorem partial_radius (i : ι) : pderiv i (radius : Poly ι) = 2 * X i := by
  classical
  simp only [radius, weightedQuadratic, map_sum, pderiv_pow, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, pderiv_X, Pi.single_apply, C_1, one_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

private theorem shifted_square_radius (T : ℝ) (F : ι → Poly ι) (i : ι) (p : Poly ι) :
    shiftedDerivative T F i (shiftedDerivative T F i (radius * p)) =
      radius * shiftedDerivative T F i (shiftedDerivative T F i p) +
        4 * (X i * shiftedDerivative T F i p) + 2 * p := by
  have hpartial : pderiv i ((2 : Poly ι) * X i) = 2 := by
    rw [show (2 : Poly ι) = C (2 : ℝ) by exact (map_ofNat C 2).symm, pderiv_C_mul]
    simp
  rw [shiftedDerivative_product, map_add]
  simp only [shiftedDerivative_product, partial_radius, hpartial]
  ring

private theorem shiftedLap_radius (T : ℝ) (F : ι → Poly ι) (p : Poly ι) :
    shiftedLaplacian T F (radius * p) =
      radius * shiftedLaplacian T F p + 4 * shiftedEuler T F p +
        C (2 * (Fintype.card ι : ℝ)) * p := by
  simp only [shiftedLaplacian, LinearMap.sum_apply, LinearMap.comp_apply,
    shifted_square_radius, shiftedEuler_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, map_mul, map_ofNat, map_natCast]
  ring

/-- The actual radial quadratic commutator of the polynomial diffusion generator. -/
def physicalJ (T : ℝ) (K : ι → ι → ℝ) (g h : ι → ℝ) : Op ι :=
  comm (physicalOp T (force K g h)) (mulOp radius)

/-- The radial word in the physical representation has the same shifted Euler grading. -/
theorem physicalJ_formula (T : ℝ) (hT : T ≠ 0) (K : ι → ι → ℝ) (g h : ι → ℝ) :
    physicalJ T K g h = (-4 * T) • shiftedEuler T (force K g h) +
      (-2 * T * (Fintype.card ι : ℝ)) • (LinearMap.id : Op ι) := by
  unfold physicalJ
  rw [physicalOp_shifted T hT K g h]
  apply LinearMap.ext
  intro p
  let F := force K g h
  let U := transformedPotential T K g h
  change (-T) • shiftedLaplacian T F (radius * p) + U * (radius * p) -
      radius * ((-T) • shiftedLaplacian T F p + U * p) =
    (-4 * T) • shiftedEuler T F p + (-2 * T * (Fintype.card ι : ℝ)) • p
  rw [shiftedLap_radius]
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, map_neg, map_ofNat]
  ring

private theorem physical_ad_multiplier (T : ℝ) (hT : T ≠ 0)
    (K : ι → ι → ℝ) (g h : ι → ℝ) :
    Function.Semiconj (mulOp : Poly ι → Op ι) ((-4 * T) • euler.toLinearMap)
      (ad (physicalJ T K g h)) := by
  intro f
  change mulOp ((-4 * T) • euler f) = ad (physicalJ T K g h) (mulOp f)
  rw [physicalJ_formula T hT K g h, ad_smul_add_id, shiftedEuler_multiplier]
  exact multiplierMap.map_smul _ _

private theorem transformed_ad_multiplier (T : ℝ) (U : Poly ι) :
    Function.Semiconj (mulOp : Poly ι → Op ι) ((-4 * T) • euler.toLinearMap)
      (ad (radialJ T U)) := by
  intro f
  change mulOp ((-4 * T) • euler f) = ad (radialJ T U) (mulOp f)
  rw [radialJ_formula, ad_smul_add_id, ordinary_euler_comm]
  exact multiplierMap.map_smul _ _

private theorem physical_ad_laplacian (T : ℝ) (hT : T ≠ 0)
    (K : ι → ι → ℝ) (g h : ι → ℝ) (hK : ∀ i j, K i j = K j i) :
    ad (physicalJ T K g h) (shiftedLaplacian T (force K g h)) =
      (-4 * T * (-2 : ℝ)) • shiftedLaplacian T (force K g h) := by
  rw [physicalJ_formula T hT K g h, ad_smul_add_id, shiftedEuler_laplacian T K g h hK, smul_smul]

/-- The exact Appendix A5 polynomial in the original radial word. -/
def physicalProjector (T : ℝ) (K : ι → ι → ℝ) (g h : ι → ℝ) (d : ℤ) : Module.End ℝ (Op ι) :=
  Polynomial.aeval (ad (physicalJ T K g h)) (projectorPolynomial T d)

/-- For each non-kinetic degree, the physical and transformed projector outputs agree. -/
theorem physicalProjector_eq_transformed (T : ℝ) (hT : T ≠ 0)
    (K : ι → ι → ℝ) (g h : ι → ℝ) (hK : ∀ i j, K i j = K j i)
    {d : ℤ} (hd : d ≠ -2) :
    physicalProjector T K g h d (physicalOp T (force K g h)) =
      projector T (transformedPotential T K g h) d (groundOp T (transformedPotential T K g h)) := by
  let U := transformedPotential T K g h
  have hkin : physicalProjector T K g h d (shiftedLaplacian T (force K g h)) = 0 := by
    unfold physicalProjector
    rw [Module.End.aeval_apply_of_mem_apply_eq_smul (physical_ad_laplacian T hT K g h hK)]
    have hk : (-2 : ℤ) ∈ degrees := by decide
    have he : (projectorPolynomial T d).eval (-4 * T * (-2 : ℝ)) = 0 := by
      simpa [Ne.symm hd] using projectorPolynomial_eval T hT (d := d) hk
    rw [he, zero_smul]
  rw [physicalOp_shifted T hT K g h, map_add, map_smul, hkin, smul_zero, zero_add]
  change physicalProjector T K g h d (mulOp U) =
    projector T U d ((-T) • laplacian + mulOp U)
  rw [map_add, map_smul, projector_laplacian T hT U hd, smul_zero, zero_add]
  unfold physicalProjector projector
  rw [aeval_on_multiplier _ _ (physical_ad_multiplier T hT K g h),
    aeval_on_multiplier _ _ (transformed_ad_multiplier T U)]

/-- The normalized degree-three Appendix A5 word in the original generator. -/
theorem physical_project_fieldSignature (T : ℝ) (hT : T ≠ 0)
    (K : ι → ι → ℝ) (g h : ι → ℝ) (hK : ∀ i j, K i j = K j i) :
    (2 * T) • physicalProjector T K g h 3 (physicalOp T (force K g h)) =
      mulOp (C173.fieldSignature g h) := by
  rw [physicalProjector_eq_transformed T hT K g h hK (by decide)]
  exact C173ForceProjectors.project_fieldSignature T hT K g h

/-- The normalized degree-four Appendix A5 word in the original generator. -/
theorem physical_project_quarticSignature (T : ℝ) (hT : T ≠ 0)
    (K : ι → ι → ℝ) (g h : ι → ℝ) (hK : ∀ i j, K i j = K j i) :
    (2 * T) • physicalProjector T K g h 4 (physicalOp T (force K g h)) =
      mulOp (C173.quarticSignature g K) := by
  rw [physicalProjector_eq_transformed T hT K g h hK (by decide)]
  exact C173ForceProjectors.project_quarticSignature T hT K g h

end C173PhysicalProjectors
