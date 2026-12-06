/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173CollectiveCommutator
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.Ring

/-!
# C173 Euler commutators and Appendix A degree projectors

The grading is by the commutator with the manuscript's radial quadratic word.
A homogeneous multiplier has its usual degree, while the Laplacian has degree
minus two. The printed Lagrange polynomials select one of those degrees.
-/

@[expose] public section

noncomputable section
open scoped BigOperators
open MvPolynomial C173CollectiveCommutator

namespace C173EulerProjectors

variable {ι : Type*}

/-- The unweighted Euler derivation on the state polynomials. -/
def euler : Derivation ℝ (Poly ι) (Poly ι) :=
  mkDerivation ℝ X

@[simp] private theorem euler_X (i : ι) : euler (X i) = X i := by
  simp only [euler, mkDerivation_X]

private theorem euler_mul (f p : Poly ι) :
    euler (f * p) = euler f * p + f * euler p := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm p, add_comm]

private theorem euler_partial (i : ι) (p : Poly ι) :
    euler (pderiv i p) = pderiv i (euler p) - pderiv i p := by
  let D : Derivation ℝ (Poly ι) (Poly ι) := pderiv i
  have hD : ⁅(euler (ι := ι)), D⁆ = -D := by
    apply derivation_ext
    intro j
    classical
    simp only [Derivation.commutator_apply, neg_apply, D, euler_X, pderiv_X,
      Pi.single_apply]
    split_ifs <;> simp
  have h := congrArg (fun P : Derivation ℝ (Poly ι) (Poly ι) => P p) hD
  change euler (D p) - D (euler p) = -D p at h
  change euler (D p) = D (euler p) - D p
  calc
    _ = (euler (D p) - D (euler p)) + D (euler p) := by abel
    _ = _ := by rw [h]; abel

variable [Fintype ι]

/-- The coordinate formula for the Euler operator in Eq. (15). -/
theorem euler_apply (p : Poly ι) : euler p = ∑ i, X i * pderiv i p := by
  classical
  have hD : (euler : Derivation ℝ (Poly ι) (Poly ι)) =
      ∑ i, (X i : Poly ι) • pderiv i := by
    apply derivation_ext
    intro j
    change euler (X j) =
      (((∑ i, (X i : Poly ι) • pderiv i : Derivation ℝ (Poly ι) (Poly ι)) :
        Poly ι →ₗ[ℝ] Poly ι) (X j))
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply, euler_X]
    simp [Pi.single_apply, smul_eq_mul]
  rw [hD]
  change (((∑ i, (X i : Poly ι) • pderiv i : Derivation ℝ (Poly ι) (Poly ι)) :
        Poly ι →ₗ[ℝ] Poly ι) p) = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

omit [Fintype ι] in
/-- Each homogeneous polynomial is an Euler eigenvector with its usual degree. -/
theorem euler_homogeneous [Finite ι] {p : Poly ι} {n : ℕ} (hp : p.IsHomogeneous n) :
    euler p = (n : ℝ) • p := by
  let := Fintype.ofFinite ι
  rw [euler_apply, hp.sum_X_mul_pderiv, Nat.cast_smul_eq_nsmul]

omit [Fintype ι] in
private theorem euler_comm_multiplier (f : Poly ι) :
    comm (euler.toLinearMap) (mulOp f) = mulOp (euler f) := by
  apply LinearMap.ext
  intro p
  change euler (f * p) - f * euler p = euler f * p
  rw [euler_mul, add_sub_cancel_right]

private theorem euler_comm_laplacian :
    comm (euler.toLinearMap) (laplacian : Op ι) = (-2 : ℝ) • laplacian := by
  apply LinearMap.ext
  intro p
  change euler (laplacian p) - laplacian (euler p) = (-2 : ℝ) • laplacian p
  simp only [laplacian, LinearMap.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
    map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [euler_partial i (pderiv i p), euler_partial i p, map_sub]
  rw [show (-2 : ℝ) = -(1 + 1) by norm_num, neg_smul, add_smul, one_smul]
  abel

/-- The unweighted radial quadratic in the Euler commutator. -/
def radialQuadratic : Poly ι := weightedQuadratic fun _ => 1

private theorem partial_radial (i : ι) : pderiv i (radialQuadratic : Poly ι) = 2 * X i := by
  classical
  simp only [radialQuadratic, weightedQuadratic, map_sum, pderiv_pow,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, pderiv_X, Pi.single_apply, C_1, one_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

private theorem laplacian_radial :
    laplacian (radialQuadratic : Poly ι) = C (2 * (Fintype.card ι : ℝ)) := by
  classical
  have h (i : ι) : pderiv i ((2 : Poly ι) * X i) = 2 := by
    rw [show (2 : Poly ι) = C (2 : ℝ) by exact (map_ofNat C 2).symm, pderiv_C_mul]
    simp [pderiv_X]
  simp only [laplacian, LinearMap.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
    partial_radial, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, map_mul,
    map_ofNat, map_natCast]
  rw [mul_comm]

/-- The exact radial quadratic commutator with the transformed generator. -/
def radialJ (T : ℝ) (U : Poly ι) : Op ι :=
  comm (groundOp T U) (mulOp radialQuadratic)

/-- Eq. (15), including the scalar term in the transformed representation. -/
theorem radialJ_formula (T : ℝ) (U : Poly ι) :
    radialJ T U = (-4 * T) • euler.toLinearMap +
      (-2 * T * (Fintype.card ι : ℝ)) • (LinearMap.id : Op ι) := by
  apply LinearMap.ext
  intro p
  change (-T) • laplacian (radialQuadratic * p) + U * (radialQuadratic * p) -
        radialQuadratic * ((-T) • laplacian p + U * p) =
    (-4 * T) • euler p + (-2 * T * (Fintype.card ι : ℝ)) • p
  rw [laplacian_mul_rule, laplacian_radial, euler_apply]
  simp only [partial_radial, mul_assoc, ← Finset.mul_sum, Algebra.smul_def,
    MvPolynomial.algebraMap_eq, map_mul, map_neg, map_ofNat]
  ring

/-- Left commutator as a linear operator on polynomial endomorphisms. -/
def ad (J : Op ι) : Module.End ℝ (Op ι) where
  toFun := comm J
  map_add' P Q := by
    apply LinearMap.ext
    intro f
    change J (P f + Q f) - (P (J f) + Q (J f)) =
      (J (P f) - P (J f)) + (J (Q f) - Q (J f))
    rw [map_add]
    abel
  map_smul' r P := by
    apply LinearMap.ext
    intro f
    change J (r • P f) - r • P (J f) = r • (J (P f) - P (J f))
    rw [map_smul, smul_sub]

private theorem radial_ad (T : ℝ) (U : Poly ι) (P : Op ι) :
    ad (radialJ T U) P = (-4 * T) • comm euler.toLinearMap P := by
  change comm (radialJ T U) P = _
  rw [radialJ_formula]
  apply LinearMap.ext
  intro f
  let r := -4 * T
  let s := -2 * T * (Fintype.card ι : ℝ)
  change (r • euler (P f) + s • P f) - P (r • euler f + s • f) =
    r • (euler (P f) - P (euler f))
  rw [map_add, map_smul, map_smul, smul_sub]
  abel

omit [Fintype ι] in
private theorem mulOp_smul (r : ℝ) (p : Poly ι) : mulOp (r • p) = r • mulOp p := by
  apply LinearMap.ext
  intro f
  change (r • p) * f = r • (p * f)
  rw [Algebra.smul_def, Algebra.smul_def, mul_assoc]

/-- The homogeneous multiplier eigenvalue for the manuscript's adjoint action. -/
theorem radial_ad_multiplier (T : ℝ) (U p : Poly ι) {d : ℕ} (hp : p.IsHomogeneous d) :
    ad (radialJ T U) (mulOp p) = (-4 * T * (d : ℝ)) • mulOp p := by
  rw [radial_ad, euler_comm_multiplier, euler_homogeneous hp, mulOp_smul, smul_smul]

/-- The Laplacian contributes the eigenvalue of degree minus two. -/
theorem radial_ad_laplacian (T : ℝ) (U : Poly ι) :
    ad (radialJ T U) laplacian = (-4 * T * (-2 : ℝ)) • laplacian := by
  rw [radial_ad, euler_comm_laplacian, smul_smul]

/-- The integer degrees in (A5), including the harmless extra root at five. -/
def degrees : Finset ℤ := {-2, 0, 1, 2, 3, 4, 5, 6}

/-- The exact scalar Lagrange polynomial in (A5). -/
def projectorPolynomial (T : ℝ) (d : ℤ) : Polynomial ℝ :=
  ∏ e ∈ degrees.erase d, Polynomial.C ((4 * T * ((e : ℝ) - (d : ℝ)))⁻¹) *
    (Polynomial.X + Polynomial.C (4 * T * (e : ℝ)))

/-- The Lagrange scalar on each of the eight printed degrees. -/
theorem projectorPolynomial_eval (T : ℝ) (hT : T ≠ 0) {d e : ℤ} (he : e ∈ degrees) :
    (projectorPolynomial T d).eval (-4 * T * (e : ℝ)) = if e = d then 1 else 0 := by
  simp only [projectorPolynomial, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_add, Polynomial.eval_X]
  by_cases h : e = d
  · subst e
    rw [ite_eq_left rfl]
    apply Finset.prod_eq_one
    intro j hj
    have hne : (j : ℝ) ≠ (d : ℝ) := by
      exact_mod_cast (Finset.mem_erase.mp hj).1
    rw [show -4 * T * (d : ℝ) + 4 * T * (j : ℝ) =
      4 * T * ((j : ℝ) - (d : ℝ)) by ring]
    exact inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) hT) (sub_ne_zero.mpr hne))
  · rw [ite_eq_right h]
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, he⟩)
    rw [show -4 * T * (e : ℝ) + 4 * T * (e : ℝ) = 0 by ring, mul_zero]

/-- The A5 polynomial acting on the adjoint action of the radial quadratic word. -/
def projector (T : ℝ) (U : Poly ι) (d : ℤ) : Module.End ℝ (Op ι) :=
  Polynomial.aeval (ad (radialJ T U)) (projectorPolynomial T d)

/-- The A5 operator retains the selected multiplier degree and annihilates the others. -/
theorem projector_multiplier (T : ℝ) (hT : T ≠ 0) (U p : Poly ι) (d : ℤ)
    {k : ℕ} (hk : (k : ℤ) ∈ degrees) (hp : p.IsHomogeneous k) :
    projector T U d (mulOp p) = if (k : ℤ) = d then mulOp p else 0 := by
  unfold projector
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul (radial_ad_multiplier T U p hp)]
  rw [← Int.cast_natCast (R := ℝ) k, projectorPolynomial_eval T hT hk]
  split_ifs <;> simp

/-- Both signature projectors remove the kinetic Laplacian term. -/
theorem projector_laplacian (T : ℝ) (hT : T ≠ 0) (U : Poly ι) {d : ℤ} (hd : d ≠ -2) :
    projector T U d laplacian = 0 := by
  unfold projector
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul (radial_ad_laplacian T U)]
  have hk : (-2 : ℤ) ∈ degrees := by decide
  have heval : (projectorPolynomial T d).eval (-4 * T * (-2 : ℝ)) = 0 := by
    simpa [Ne.symm hd] using projectorPolynomial_eval T hT (d := d) hk
  rw [heval, zero_smul]

end C173EulerProjectors
