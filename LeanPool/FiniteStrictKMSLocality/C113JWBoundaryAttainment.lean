/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113BoundaryAttainment
public import LeanPool.FiniteStrictKMSLocality.C113BoundaryKrylov
public import LeanPool.FiniteStrictKMSLocality.C113JacobiModal
public import LeanPool.FiniteStrictKMSLocality.C113JacobiSpectrum
public import LeanPool.FiniteStrictKMSLocality.C113JWGauge

/-! Boundary-local solutions in the Jordan–Wigner coefficient model. -/

@[expose] public section

open Matrix NormedSpace Polynomial
open scoped Matrix Matrix.Norms.Operator Polynomial

namespace C113.JW

noncomputable section

variable {m : ℕ}

/-- Hermitian symmetry of the real open Jacobi matrix. -/
theorem jacobi_isHermitian (γ : Fin m → ℝ) (β : ℝ) : (jacobi γ β).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (jacobi_transpose γ β)

private def phaseMatrixUnit (m : ℕ) : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ˣ where
  val := Matrix.diagonal phase
  inv := Matrix.diagonal fun i => (phase i)⁻¹
  val_inv := by simp [phase_ne_zero]
  inv_val := by simp [phase_ne_zero]

/-- The diagonal Majorana phase as a linear equivalence. -/
def phaseGauge (m : ℕ) : (Fin (m + 1) → ℂ) ≃ₗ[ℂ] (Fin (m + 1) → ℂ) :=
  { (Matrix.diagonal phase : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).mulVecLin with
    invFun := (Matrix.diagonal fun i : Fin (m + 1) => (phase i)⁻¹).mulVecLin
    left_inv := fun v => by
      change (((phaseMatrixUnit m)⁻¹).val : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *ᵥ
        ((phaseMatrixUnit m : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    right_inv := fun v => by
      change (phaseMatrixUnit m : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *ᵥ
        ((((phaseMatrixUnit m)⁻¹).val : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] }

private theorem phaseGauge_apply (v : Fin (m + 1) → ℂ) (i : Fin (m + 1)) :
    phaseGauge m v i = phase i * v i := by
  change (Matrix.diagonal phase *ᵥ v) i = phase i * v i
  exact Matrix.mulVec_diagonal _ _ _

/-- Physical Majorana coefficients expressed in the real Jacobi eigenbasis
after undoing the diagonal phase in Appendix A.2. -/
def physicalJacobiModes (γ : Fin m → ℝ) (β : ℝ) :
    (Fin (m + 1) → ℂ) ≃ₗ[ℂ] (Fin (m + 1) → ℂ) :=
  (phaseGauge m).symm.trans (jacobiModes (jacobi_isHermitian γ β))

private theorem phased_exponential (γ : Fin m → ℝ) (β t : ℝ) :
    exp (t • skewJacobi γ β) =
      (phaseMatrixUnit m : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
        complexifyMatrix (exp (t • jacobi γ β)) * ((phaseMatrixUnit m)⁻¹).val := by
  have h : t • skewJacobi γ β =
      (phaseMatrixUnit m : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
        complexifyMatrix (t • jacobi γ β) * ((phaseMatrixUnit m)⁻¹).val := by
    have hs : complexifyMatrix (t • jacobi γ β) = t • complexifyMatrix (jacobi γ β) := by
      ext i j
      change ((t * jacobi γ β i j : ℝ) : ℂ) = (t : ℂ) * (jacobi γ β i j : ℂ)
      norm_cast
    rw [hs, Matrix.mul_smul, Matrix.smul_mul, skewJacobi_eq_diagonal_gauge]
    rfl
  rw [h, Matrix.exp_units_conj, complexifyMatrix_exp]

/-- Exact same-gauge modal action for any real multiple of the thermal generator. -/
theorem physicalJacobiModes_exp_mulVec (γ : Fin m → ℝ) (β t : ℝ)
    (v : Fin (m + 1) → ℂ) (i : Fin (m + 1)) :
    physicalJacobiModes γ β (exp (t • skewJacobi γ β) *ᵥ v) i =
      (Real.exp (t * (jacobi_isHermitian γ β).eigenvalues i) : ℂ) *
        physicalJacobiModes γ β v i := by
  rw [phased_exponential γ β t]
  let G := phaseMatrixUnit m
  have he :
      (phaseGauge m).symm (((G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
        complexifyMatrix (exp (t • jacobi γ β)) * (G⁻¹).val) *ᵥ v) =
        complexifyMatrix (exp (t • jacobi γ β)) *ᵥ (phaseGauge m).symm v := by
    change ((G⁻¹).val : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *ᵥ
      (((G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
      complexifyMatrix (exp (t • jacobi γ β)) * (G⁻¹).val) *ᵥ v) =
      complexifyMatrix (exp (t • jacobi γ β)) *ᵥ (((G⁻¹).val : Matrix _ _ ℂ) *ᵥ v)
    rw [Matrix.mulVec_mulVec, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul,
      ← Matrix.mulVec_mulVec]
  change jacobiModes (jacobi_isHermitian γ β) ((phaseGauge m).symm
      ((G.val * complexifyMatrix (exp (t • jacobi γ β)) * (G⁻¹).val) *ᵥ v)) i = _
  rw [he]
  exact jacobiModes_exp_mulVec _ _ _ _

/-- Entrywise conjugation of Majorana coefficients as a real linear map. -/
def coefficientConjugation (m : ℕ) :
    (Fin (m + 1) → ℂ) →ₗ[ℝ] (Fin (m + 1) → ℂ) :=
  LinearMap.pi fun i => Complex.conjAe.toLinearMap.comp (LinearMap.proj i)

/-- Modular reversal on the physical linear-Majorana coefficient space. -/
def coefficientReversal (γ : Fin m → ℝ) (β : ℝ) :
    (Fin (m + 1) → ℂ) →ₗ[ℝ] (Fin (m + 1) → ℂ) :=
  (exp (skewJacobi γ β)).mulVecLin.restrictScalars ℝ ∘ₗ coefficientConjugation m

theorem coefficientReversal_apply (γ : Fin m → ℝ) (β : ℝ) (v : Fin (m + 1) → ℂ) :
    coefficientReversal γ β v =
      exp (skewJacobi γ β) *ᵥ fun i => (starRingEnd ℂ) (v i) :=
  rfl

private theorem skewJacobi_conjugate (γ : Fin m → ℝ) (β : ℝ) :
    (starRingEnd ℂ).mapMatrix (skewJacobi γ β) = -skewJacobi γ β := by
  unfold skewJacobi
  rw [map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sub]
  change (Matrix.single i.succ i.castSucc (Complex.I * (β : ℂ) * (γ i : ℂ))).map
      (starRingEnd ℂ) -
    (Matrix.single i.castSucc i.succ (Complex.I * (β : ℂ) * (γ i : ℂ))).map
      (starRingEnd ℂ) = _
  simp [Matrix.map_single, Complex.conj_I, Complex.conj_ofReal, ← Matrix.single_neg]; abel

private theorem exp_conjugate (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    (starRingEnd ℂ).mapMatrix (exp S) = exp ((starRingEnd ℂ).mapMatrix S) := by
  exact NormedSpace.map_exp ((starRingEnd ℂ).mapMatrix)
    (continuous_matrix fun i j => Complex.continuous_conj.comp
      ((continuous_apply j).comp (continuous_apply i))) S

private theorem coefficientReversal_eq_conjugate_inverse (γ : Fin m → ℝ) (β : ℝ)
    (v : Fin (m + 1) → ℂ) :
    coefficientReversal γ β v =
      coefficientConjugation m (exp (-skewJacobi γ β) *ᵥ v) := by
  ext i
  rw [coefficientReversal_apply]
  change _ = (starRingEnd ℂ) ((exp (-skewJacobi γ β) *ᵥ v) i)
  rw [RingHom.map_mulVec]
  congr 2
  change exp (skewJacobi γ β) = (starRingEnd ℂ).mapMatrix (exp (-skewJacobi γ β))
  rw [exp_conjugate, map_neg, skewJacobi_conjugate, neg_neg]

private theorem coefficientReversal_inverse_apply (γ : Fin m → ℝ) (β : ℝ)
    (v : Fin (m + 1) → ℂ) :
    exp (-skewJacobi γ β) *ᵥ coefficientReversal γ β v = coefficientConjugation m v := by
  rw [coefficientReversal_apply, Matrix.mulVec_mulVec,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl (skewJacobi γ β)).neg_left,
    neg_add_cancel, NormedSpace.exp_zero, Matrix.one_mulVec]
  rfl

theorem coefficientReversal_involutive (γ : Fin m → ℝ) (β : ℝ) :
    Function.Involutive (coefficientReversal γ β) := by
  intro v
  rw [coefficientReversal_eq_conjugate_inverse, coefficientReversal_inverse_apply]
  ext i
  exact star_star (v i)

theorem coefficientReversal_I (γ : Fin m → ℝ) (β : ℝ) (v : Fin (m + 1) → ℂ) :
    coefficientReversal γ β (Complex.I • v) = -Complex.I • coefficientReversal γ β v := by
  rw [coefficientReversal_apply, coefficientReversal_apply, ← Matrix.mulVec_smul]
  congr 1
  ext i
  change (starRingEnd ℂ) (Complex.I * v i) = -Complex.I * (starRingEnd ℂ) (v i)
  rw [map_mul, Complex.conj_I]

private def boundaryWindow (m q : ℕ) : Submodule ℂ (Fin (m + 1) → ℂ) where
  carrier := {v | ∀ i : Fin (m + 1), q ≤ i.val → v i = 0}
  zero_mem' := by simp
  add_mem' := fun hx hy i hi => by simp [hx i hi, hy i hi]
  smul_mem' := fun z _ hx i hi => by simp [hx i hi]

/-- The actual open Ising coefficient reversal has a boundary-supported fixed vector
with every physical Jacobi modal coefficient nonzero. -/
theorem exists_JW_boundary_coefficients (γ : Fin m → ℝ) (β : ℝ)
    (hγ : ∀ r, 0 < γ r) (hβ : 0 < β)
    {q : ℕ} (hq : 2 ≤ q) (hcut : q ≤ m + 1) (hwide : m + 1 + 1 ≤ 2 * q) :
    ∃ x : Fin (m + 1) → ℂ, (∀ i, q ≤ i.val → x i = 0) ∧
      (∀ i, q ≤ i.val → (exp (-skewJacobi γ β) *ᵥ x) i = 0) ∧
      coefficientReversal γ β x = x ∧ ∀ i, physicalJacobiModes γ β x i ≠ 0 := by
  let A := jacobi γ β
  let hA := jacobi_isHermitian γ β
  let Ac := complexifyMatrix A
  let U := boundaryWindow m q
  have hband (i j : Fin (m + 1)) (_ : i ≠ j) (hn : ¬ C113Jacobi.Neighbor i j) :
      A i j = 0 := jacobi_entry_zero γ β hn
  have hedge (i j : Fin (m + 1)) (hij : i.val + 1 = j.val) : A i j ≠ 0 :=
    (jacobi_entry_pos γ β hγ hβ (Or.inl hij)).ne'
  have hcband (i j : Fin (m + 1)) (hij : j.val + 1 < i.val) : Ac i j = 0 := by
    change ((A i j : ℝ) : ℂ) = 0
    rw [hband i j (by intro he; rw [he] at hij; omega) (by
      intro hn
      rcases hn with hn | hn <;> omega), Complex.ofReal_zero]
  have hcedge (i : Fin m) : Ac i.succ i.castSucc ≠ 0 := by
    change ((A i.succ i.castSucc : ℝ) : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr
      (jacobi_entry_pos γ β hγ hβ (Or.inr rfl)).ne'
  let first (i : Fin (m + 1)) := jacobiModes hA (Pi.single 0 1) i
  have hfirst (i : Fin (m + 1)) : first i ≠ 0 := by
    change jacobiModes hA (Pi.single 0 1) i ≠ 0
    rw [jacobiModes_single]
    exact Complex.ofReal_ne_zero.mpr
      (C113Jacobi.eigenvectorBasis_first_ne_zero hA hband hedge i)
  let poly (p : ℂ[X]) := phaseGauge m (boundaryPolynomial (q := q) Ac p)
  have hpoly (p : ℂ[X]) (hp : p ∈ degreeLT ℂ q) : poly p ∈ U ∧
      ∀ i, physicalJacobiModes γ β (poly p) i = first i * p.eval (hA.eigenvalues i : ℂ) := by
    constructor
    · intro i hi
      change phaseGauge m (boundaryPolynomial (q := q) Ac p) i = 0
      have hz := (exists_boundaryPolynomial hcband hcedge hcut
        (boundaryPolynomial (q := q) Ac p)).mpr ⟨p, hp, rfl⟩
      rw [phaseGauge_apply, hz i hi, mul_zero]
    · intro i
      change jacobiModes hA ((phaseGauge m).symm (phaseGauge m
        (boundaryPolynomial (q := q) Ac p))) i = _
      rw [LinearEquiv.symm_apply_apply, mul_comm]
      exact boundaryPolynomial_modal Ac ((LinearMap.proj i).comp (jacobiModes hA).toLinearMap)
        _ (fun v => jacobiModes_mulVec hA v i) hp
  let Rinv := (exp (-skewJacobi γ β)).mulVecLin
  have hRinv (x : Fin (m + 1) → ℂ) (i : Fin (m + 1)) :
      physicalJacobiModes γ β (Rinv x) i =
        (Real.exp (-(hA.eigenvalues i)) : ℂ) * physicalJacobiModes γ β x i := by
    change physicalJacobiModes γ β (exp (-skewJacobi γ β) *ᵥ x) i = _
    simpa using physicalJacobiModes_exp_mulVec γ β (-1) x i
  have hconj (x : Fin (m + 1) → ℂ) (hx : x ∈ U) : coefficientConjugation m x ∈ U := by
    intro i hi
    change (starRingEnd ℂ) (x i) = 0
    exact (map_eq_zero_iff _ star_injective).mpr (hx i hi)
  exact exists_all_mode_boundary_vector hq (by simpa using hwide)
    hA.eigenvalues (C113Jacobi.eigenvalues_injective hA hband hedge) U
    (physicalJacobiModes γ β) first hfirst poly hpoly Rinv hRinv
    (coefficientReversal γ β) (coefficientReversal_involutive γ β)
    (coefficientReversal_I γ β) (coefficientConjugation m) hconj
    (coefficientReversal_eq_conjugate_inverse γ β) (coefficientReversal_inverse_apply γ β)

end

end C113.JW
