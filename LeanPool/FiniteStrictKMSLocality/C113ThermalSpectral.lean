/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113ThermalNormBound
public import Mathlib.Analysis.Matrix.Spectrum

/-!
Actual finite Hermitian spectral transport of DRE13's thermal completion.
The spectral theorem and thermal-kernel representation are established prior
art. This module removes the diagonal-coordinate restriction without assuming
the desired exponential or integral identity. No CP semigroup is asserted.
-/

@[expose] public section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace C113.ThermalSpectral
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Conjugation into the basis determined by a unitary matrix. -/
def conjugate (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  (U : Matrix n n ℂ) * A * star (U : Matrix n n ℂ)

/-- Unitary conjugation as a continuous linear map. -/
def conjugateCLM (U : Matrix.unitaryGroup n ℂ) :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ where
  toFun := conjugate U
  map_add' A B := by simp [conjugate, Matrix.mul_add, Matrix.add_mul]
  map_smul' z A := by simp [conjugate]
  cont := (continuous_const.mul continuous_id).mul continuous_const

lemma norm_conjugate (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ‖conjugate U A‖ = ‖A‖ := by
  rw [conjugate, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem U.property),
    CStarRing.norm_mem_unitary_mul _ U.property]

lemma conjugate_mul (U : Matrix.unitaryGroup n ℂ) (A B : Matrix n n ℂ) :
    conjugate U (A * B) = conjugate U A * conjugate U B := by
  unfold conjugate
  conv_rhs => rw [show (U : Matrix n n ℂ) * A * star (U : Matrix n n ℂ) *
    ((U : Matrix n n ℂ) * B * star (U : Matrix n n ℂ)) =
    (U : Matrix n n ℂ) * A * (star (U : Matrix n n ℂ) * U) * B * star (U : Matrix n n ℂ) by
    noncomm_ring]
  rw [Unitary.coe_star_mul_self, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

lemma conjugate_inverse (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    conjugate U (conjugate (star U) A) = A := by
  simp only [conjugate, Unitary.coe_star, star_star]
  calc
    (U : Matrix n n ℂ) * (star (U : Matrix n n ℂ) * A * U) * star (U : Matrix n n ℂ) =
      ((U : Matrix n n ℂ) * star (U : Matrix n n ℂ)) * A *
        ((U : Matrix n n ℂ) * star (U : Matrix n n ℂ)) := by noncomm_ring
    _ = A := by
      have hu : (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 := by
        simpa only [Unitary.coe_star] using Unitary.coe_mul_star_self U
      rw [hu]; simp

lemma exp_conjugate (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    NormedSpace.exp (conjugate U A) = conjugate U (NormedSpace.exp A) := by
  have h := Matrix.exp_units_conj (Unitary.toUnits U) A
  change NormedSpace.exp ((U : Matrix n n ℂ) * A * (↑U⁻¹ : Matrix n n ℂ)) =
    (U : Matrix n n ℂ) * NormedSpace.exp A * (↑U⁻¹ : Matrix n n ℂ) at h
  simpa only [conjugate, ← Unitary.star_eq_inv, Unitary.coe_star] using h

lemma spectral_decomposition {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    H = conjugate hH.eigenvectorUnitary (C113.diagonalHamiltonian hH.eigenvalues) := by
  simpa [conjugate, Unitary.conjStarAlgAut_apply, C113.diagonalHamiltonian,
    Function.comp_def] using hH.spectral_theorem

/-- The complex time-evolution exponential of the Hamiltonian. -/
def timeExp (H : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp (((t : ℂ) * Complex.I) • H)

/-- The Heisenberg evolution by conjugation with the time exponential. -/
def tau (H : Matrix n n ℂ) (t : ℝ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  timeExp H t * A * timeExp H (-t)

/-- The kernel-weighted antisymmetric part of the Heisenberg evolution. -/
def integrand (β : ℝ) (H A : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  (Real.sinh (2 * Real.pi * t / β))⁻¹ • (tau H t A - tau H (-t) A)

/-- Defined using the actual installed Hermitian spectral theorem. -/
def completion {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ)
    (A : Matrix n n ℂ) : Matrix n n ℂ :=
  conjugate hH.eigenvectorUnitary
    (C113.thermalCompletion (C113.gibbsMass β hH.eigenvalues)
      (conjugate (star hH.eigenvectorUnitary) A))

lemma timeExp_transport {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    timeExp H t = conjugate hH.eigenvectorUnitary
      (C113.ThermalMatrix.timeExp hH.eigenvalues t) := by
  rw [timeExp]
  conv_lhs => arg 1; arg 2; rw [spectral_decomposition hH]
  have hs (z : ℂ) (D : Matrix n n ℂ) :
      z • conjugate hH.eigenvectorUnitary D =
        conjugate hH.eigenvectorUnitary (z • D) := by
    simp [conjugate]
  rw [hs, exp_conjugate]
  rfl

lemma tau_transport {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (t : ℝ) (A : Matrix n n ℂ) :
    tau H t A = conjugate hH.eigenvectorUnitary
      (C113.ThermalMatrix.tau hH.eigenvalues t
        (conjugate (star hH.eigenvectorUnitary) A)) := by
  rw [tau, timeExp_transport hH, timeExp_transport hH]
  conv_lhs => arg 1; arg 2; rw [← conjugate_inverse hH.eigenvectorUnitary A]
  rw [← conjugate_mul, ← conjugate_mul]
  rfl

lemma integrand_transport {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (β t : ℝ) (A : Matrix n n ℂ) :
    integrand β H A t = conjugate hH.eigenvectorUnitary
      (C113.ThermalMatrix.integrand β hH.eigenvalues
        (conjugate (star hH.eigenvectorUnitary) A) t) := by
  rw [integrand, tau_transport hH, tau_transport hH]
  change _ = conjugateCLM hH.eigenvectorUnitary _
  rw [C113.ThermalMatrix.integrand, map_smul, map_sub]
  rfl

/-- Genuine L2 matrix Bochner integrability for every finite Hermitian H. -/
theorem integrableOn_integrand {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (A : Matrix n n ℂ) :
    IntegrableOn (integrand β H A) (Ioi 0) := by
  have he : integrand β H A = fun t ↦ conjugate hH.eigenvectorUnitary
      (C113.ThermalMatrix.integrand β hH.eigenvalues
        (conjugate (star hH.eigenvectorUnitary) A) t) :=
    funext (integrand_transport hH β · A)
  rw [he]
  exact (conjugateCLM hH.eigenvectorUnitary).integrable_comp
    (C113.ThermalMatrix.integrableOn_integrand hβ _ _)

/-- Source Eq. (8) for arbitrary finite Hermitian H, with its actual exponential
convention. The completion is not defined by this integral. -/
theorem completion_eq_actual_integral {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (A : Matrix n n ℂ) :
    completion hH β A = (1 / β : ℝ) • ∫ t : ℝ in Ioi 0, integrand β H A t := by
  rw [completion, C113.ThermalMatrix.thermalCompletion_eq_integral hβ]
  simp_rw [integrand_transport hH]
  change conjugateCLM hH.eigenvectorUnitary _ = _
  rw [map_smul]
  congr 1
  exact ((conjugateCLM hH.eigenvectorUnitary).integral_comp_comm
    (C113.ThermalMatrix.integrableOn_integrand hβ _ _)).symm

lemma conjugate_add (U : Matrix.unitaryGroup n ℂ) (A B : Matrix n n ℂ) :
    conjugate U (A + B) = conjugate U A + conjugate U B := by
  simp [conjugate, Matrix.mul_add, Matrix.add_mul]

lemma conjugate_sub (U : Matrix.unitaryGroup n ℂ) (A B : Matrix n n ℂ) :
    conjugate U (A - B) = conjugate U A - conjugate U B := by
  simp [conjugate, Matrix.mul_sub, Matrix.sub_mul]

lemma conjugate_smul (U : Matrix.unitaryGroup n ℂ) (z : ℂ) (A : Matrix n n ℂ) :
    conjugate U (z • A) = z • conjugate U A := by simp [conjugate]

/-- Exact modular exponential in the same actual spectral coordinates. -/
lemma modular_exponential_transport {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    NormedSpace.exp ((-β / 2 : ℂ) • H) = conjugate hH.eigenvectorUnitary
      (C113.modularDiagonal (C113.gibbsMass β hH.eigenvalues)) := by
  conv_lhs => arg 1; arg 2; rw [spectral_decomposition hH]
  rw [← conjugate_smul, exp_conjugate, ← C113.modularDiagonal_eq_hamiltonian_exp]

/-- Source completion equation with the actual non-diagonal exponential M. -/
theorem completion_sylvester {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (β : ℝ) (A : Matrix n n ℂ) :
    let M := NormedSpace.exp ((-β / 2 : ℂ) • H)
    completion hH β A * M + M * completion hH β A =
      (Complex.I / 2) • (A * M - M * A) := by
  dsimp only
  have hs := congrArg (conjugate hH.eigenvectorUnitary)
    (C113.thermalCompletion_sylvester (C113.gibbsMass β hH.eigenvalues)
      (fun i ↦ Real.exp_pos _) (conjugate (star hH.eigenvectorUnitary) A))
  simp only [conjugate_add, conjugate_mul, conjugate_smul, conjugate_sub,
    conjugate_inverse] at hs
  simpa only [completion, modular_exponential_transport hH] using hs

lemma norm_commutator_transport {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (A : Matrix n n ℂ) :
    ‖C113.ThermalDynamics.commutator hH.eigenvalues
      (conjugate (star hH.eigenvectorUnitary) A)‖ = ‖H * A - A * H‖ := by
  have hc : conjugate hH.eigenvectorUnitary
      (C113.ThermalDynamics.commutator hH.eigenvalues
        (conjugate (star hH.eigenvectorUnitary) A)) = H * A - A * H := by
    rw [C113.ThermalDynamics.commutator, conjugate_sub, conjugate_mul, conjugate_mul,
      conjugate_inverse, ← spectral_decomposition hH]
  rw [← hc, norm_conjugate]

/-- Source Theorem A Eq. (7), now for every finite Hermitian Hamiltonian and
arbitrary complex input. All dynamics and analytic premises are discharged. -/
theorem completion_commutator_bound {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (A : Matrix n n ℂ) (hA : A ≠ 0) :
    ‖completion hH β A‖ ≤ ‖A‖ *
      C113.ThermalNormBound.g (β * ‖H * A - A * H‖ / ‖A‖) := by
  have ha : conjugate (star hH.eigenvectorUnitary) A ≠ 0 := by
    apply norm_pos_iff.mp
    rw [norm_conjugate]
    exact norm_pos_iff.mpr hA
  have hb := C113.ThermalNormBound.thermalCompletion_commutator_bound hβ
    hH.eigenvalues (conjugate (star hH.eigenvectorUnitary) A) ha
  simpa only [completion, norm_conjugate, norm_commutator_transport] using hb

/-- Source Theorem A Eq. (6), with W the actual range of H's Hermitian
spectral eigenvalues, including zero input. -/
theorem completion_energy_width_bound [Nonempty n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) (A : Matrix n n ℂ) :
    ‖completion hH β A‖ ≤ C113.ThermalNormBound.g
      (β * C113.ThermalNormBound.energyWidth hH.eigenvalues) * ‖A‖ := by
  have hb := C113.ThermalNormBound.thermalCompletion_energy_width_bound hβ
    hH.eigenvalues (conjugate (star hH.eigenvectorUnitary) A)
  simpa only [completion, norm_conjugate] using hb

/-- The actual source completion vanishes for a commuting input. -/
theorem completion_eq_zero_of_commuting {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (A : Matrix n n ℂ) (hcomm : H * A - A * H = 0) :
    completion hH β A = 0 := by
  have hdiag : C113.ThermalDynamics.commutator hH.eigenvalues
      (conjugate (star hH.eigenvectorUnitary) A) = 0 := by
    apply norm_eq_zero.mp
    rw [norm_commutator_transport, hcomm, norm_zero]
  rw [completion, C113.ThermalNormBound.thermalCompletion_eq_zero_of_commutator_eq_zero
    hβ hH.eigenvalues _ hdiag]
  simp [conjugate]

/-- Hermitian source input gives an actual Hermitian Hamiltonian completion. -/
theorem completion_hermitian {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (β : ℝ) {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (completion hH β A).IsHermitian := by
  have ha : (conjugate (star hH.eigenvectorUnitary) A).IsHermitian := by
    simpa only [conjugate, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Matrix.isHermitian_mul_mul_conjTranspose (star hH.eigenvectorUnitary : Matrix n n ℂ) hA
  have hb := C113.thermalCompletion_hermitian (C113.gibbsMass β hH.eigenvalues) ha
  simpa only [completion, conjugate, Matrix.star_eq_conjTranspose] using
    Matrix.isHermitian_mul_mul_conjTranspose (hH.eigenvectorUnitary : Matrix n n ℂ) hb

lemma diagonal_sylvester_unique (m : n → ℝ) (hm : ∀ i, 0 < m i)
    (A B : Matrix n n ℂ)
    (hB : B * C113.modularDiagonal m + C113.modularDiagonal m * B =
      (Complex.I / 2) • (A * C113.modularDiagonal m - C113.modularDiagonal m * A)) :
    B = C113.thermalCompletion m A := by
  have hT := C113.thermalCompletion_sylvester m hm A
  ext i j
  have hb := congrFun (congrFun hB i) j
  have ht := congrFun (congrFun hT i) j
  simp only [C113.modularDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hb ht
  have hn : (m i : ℂ) + m j ≠ 0 := by
    norm_cast
    linarith [hm i, hm j]
  apply (mul_right_cancel₀ hn)
  linear_combination hb - ht

/-- The transported formula is the unique solution of the actual source
modular Sylvester equation, not just a coordinate-selected candidate. -/
theorem completion_unique {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (β : ℝ) (A B : Matrix n n ℂ)
    (hB : let M := NormedSpace.exp ((-β / 2 : ℂ) • H)
      B * M + M * B = (Complex.I / 2) • (A * M - M * A)) :
    B = completion hH β A := by
  have hinv (D : Matrix n n ℂ) :
      conjugate (star hH.eigenvectorUnitary) (conjugate hH.eigenvectorUnitary D) = D := by
    simpa only [star_star] using conjugate_inverse (star hH.eigenvectorUnitary) D
  dsimp only at hB
  have hs := congrArg (conjugate (star hH.eigenvectorUnitary)) hB
  rw [modular_exponential_transport hH] at hs
  simp only [conjugate_add, conjugate_mul, conjugate_smul, conjugate_sub, hinv] at hs
  have he := diagonal_sylvester_unique (C113.gibbsMass β hH.eigenvalues)
    (fun i ↦ Real.exp_pos _) (conjugate (star hH.eigenvectorUnitary) A)
    (conjugate (star hH.eigenvectorUnitary) B) hs
  have he' := congrArg (conjugate hH.eigenvectorUnitary) he
  simpa only [conjugate_inverse, completion] using he'

end
end C113.ThermalSpectral
