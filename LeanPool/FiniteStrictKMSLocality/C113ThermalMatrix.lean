/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113DiagonalGibbs
public import LeanPool.FiniteStrictKMSLocality.C113ThermalScalar
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Data.Matrix.Basis

/-!
Actual diagonal-Hamiltonian matrix thermal integral for source DRE13 §2 Eq. (8).
The time evolution uses the actual matrix exponential and multiplication, with
τ_t(A)=exp(itH) A exp(-itH). The integral is a genuine finite-matrix Bochner
integral with the L2 operator norm, rather than only an entrywise definition.
The standard thermal-kernel method is established prior art credited to
Ding–Li–Lin [S2] in the supplied research source. This is an analytic bridge;
it does not prove Theorem A's operator-norm bound or a general spectral theorem.
-/

@[expose] public section

open Matrix MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator Topology
namespace C113.ThermalMatrix
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The diagonal time-evolution matrix for a list of energies. -/
def timeExp (E : n → ℝ) (t : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp (((t : ℂ) * Complex.I) • C113.diagonalHamiltonian E)

/-- Conjugation by the diagonal time-evolution matrix. -/
def tau (E : n → ℝ) (t : ℝ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  timeExp E t * A * timeExp E (-t)

/-- Source's singular difference kernel, with real scalar division. -/
def integrand (β : ℝ) (E : n → ℝ) (A : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  (Real.sinh (2 * Real.pi * t / β))⁻¹ • (tau E t A - tau E (-t) A)

lemma timeExp_eq_diagonal (E : n → ℝ) (t : ℝ) :
    timeExp E t = Matrix.diagonal (fun i ↦ Complex.exp (((t * E i : ℝ) : ℂ) * Complex.I)) := by
  have hd : ((t : ℂ) * Complex.I) • C113.diagonalHamiltonian E =
      Matrix.diagonal (fun i ↦ ((t * E i : ℝ) : ℂ) * Complex.I) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [C113.diagonalHamiltonian]
      ring
    · simp [C113.diagonalHamiltonian, h]
  rw [timeExp, hd, Matrix.exp_diagonal]
  congr 1
  ext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]

lemma tau_apply (E : n → ℝ) (t : ℝ) (A : Matrix n n ℂ) (i j : n) :
    tau E t A i j = Complex.exp ((((E i - E j) * t : ℝ) : ℂ) * Complex.I) * A i j := by
  rw [tau, timeExp_eq_diagonal, timeExp_eq_diagonal]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  calc
    Complex.exp (↑(t * E i) * Complex.I) * A i j * Complex.exp (↑(-t * E j) * Complex.I) =
        (Complex.exp (↑(t * E i) * Complex.I) * Complex.exp (↑(-t * E j) * Complex.I)) * A i j := by
      ring
    _ = Complex.exp ((((E i - E j) * t : ℝ) : ℂ) * Complex.I) * A i j := by
      rw [← Complex.exp_add]
      congr 2
      push_cast
      ring

lemma cexp_difference (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (((-x : ℝ) : ℂ) * Complex.I) =
      (2 * Complex.I) * (Real.sin x : ℂ) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I]
  simp
  ring

lemma tau_difference_apply (E : n → ℝ) (t : ℝ) (A : Matrix n n ℂ) (i j : n) :
    (tau E t A - tau E (-t) A) i j =
      ((2 * Complex.I) * A i j) * (Real.sin ((E i - E j) * t) : ℂ) := by
  simp only [Matrix.sub_apply, tau_apply]
  rw [show (E i - E j) * (-t) = -((E i - E j) * t) by ring, ← sub_mul, cexp_difference]
  ring

lemma integrand_apply (β : ℝ) (E : n → ℝ) (A : Matrix n n ℂ) (t : ℝ) (i j : n) :
    integrand β E A t i j =
      ((2 * Complex.I) * A i j) *
        (Real.sin ((E i - E j) * t) / Real.sinh (2 * Real.pi * t / β) : ℝ) := by
  rw [integrand, Matrix.smul_apply, tau_difference_apply]
  simp [Complex.real_smul]
  ring

/-- Finite-entry integrability implies actual matrix Bochner integrability in
its L2 operator norm. The proof reconstructs the matrix as a finite sum of
integrable scalar functions times constant matrix units. -/
lemma integrableOn_matrix_of_entries {f : ℝ → Matrix n n ℂ} {s : Set ℝ}
    (hf : ∀ i j, IntegrableOn (fun t ↦ f t i j) s) : IntegrableOn f s := by
  have he : f = fun t ↦ ∑ i : n, ∑ j : n, (f t i j) • Matrix.single i j (1 : ℂ) := by
    funext t
    simpa [Matrix.smul_single] using Matrix.matrix_eq_sum_single (f t)
  rw [he]
  apply integrable_finsetSum
  intro i hi
  apply integrable_finsetSum
  intro j hj
  exact (hf i j).smul_const _

lemma integrableOn_integrand_entry {β : ℝ} (hβ : 0 < β) (E : n → ℝ)
    (A : Matrix n n ℂ) (i j : n) :
    IntegrableOn (fun t ↦ integrand β E A t i j) (Ioi 0) := by
  simp_rw [integrand_apply]
  exact ((C113.ThermalScalar.integrableOn_thermal_kernel hβ (E i - E j)).ofReal).const_mul _

/-- Absolute Bochner integrability of the source matrix difference kernel. -/
theorem integrableOn_integrand {β : ℝ} (hβ : 0 < β) (E : n → ℝ) (A : Matrix n n ℂ) :
    IntegrableOn (integrand β E A) (Ioi 0) :=
  integrableOn_matrix_of_entries (integrableOn_integrand_entry hβ E A)

/-- Continuous complex-linear matrix entry map in the actual L2 operator norm. -/
def entryCLM (i j : n) : Matrix n n ℂ →L[ℂ] ℂ where
  toFun A := A i j
  map_add' _A _B := rfl
  map_smul' _c _A := rfl
  cont := continuous_apply_apply i j

lemma matrix_integral_apply {f : ℝ → Matrix n n ℂ} {s : Set ℝ}
    (hf : IntegrableOn f s) (i j : n) :
    (∫ t : ℝ in s, f t) i j = ∫ t : ℝ in s, f t i j := by
  exact ((entryCLM i j).integral_comp_comm hf).symm

/-- Source Eq. (8) in the explicitly diagonal energy representation, for any
finite complex input matrix. The actual exponential evolution and the genuine
Bochner integral are joined to the already verified canonical completion. -/
theorem thermalCompletion_eq_integral {β : ℝ} (hβ : 0 < β) (E : n → ℝ)
    (A : Matrix n n ℂ) :
    C113.thermalCompletion (C113.gibbsMass β E) A =
      (1 / β : ℝ) • ∫ t : ℝ in Ioi 0, integrand β E A t := by
  rw [C113.thermalCompletion_eq_tanh]
  ext i j
  rw [Matrix.smul_apply, matrix_integral_apply (integrableOn_integrand hβ E A)]
  simp_rw [integrand_apply]
  rw [integral_const_mul, integral_complex_ofReal,
    C113.ThermalScalar.integral_thermal_kernel hβ (E i - E j)]
  simp [Complex.real_smul]
  field_simp [hβ.ne']
  ring

/-- The same identity with the source's matrix-exponential convention visible
in its statement. There is no supplied integral-equality hypothesis. -/
theorem actual_diagonal_thermal_integral {β : ℝ} (hβ : 0 < β) (E : n → ℝ)
    (A : Matrix n n ℂ) :
    C113.thermalCompletion (C113.gibbsMass β E) A =
      (1 / β : ℝ) • ∫ t : ℝ in Ioi 0,
        (Real.sinh (2 * Real.pi * t / β))⁻¹ •
          (NormedSpace.exp (((t : ℂ) * Complex.I) • C113.diagonalHamiltonian E) * A *
              NormedSpace.exp ((-(t : ℂ) * Complex.I) • C113.diagonalHamiltonian E) -
            NormedSpace.exp ((-(t : ℂ) * Complex.I) • C113.diagonalHamiltonian E) * A *
              NormedSpace.exp (((t : ℂ) * Complex.I) • C113.diagonalHamiltonian E)) := by
  simpa [integrand, tau, timeExp] using thermalCompletion_eq_integral hβ E A

/-- Explicit norm-integrability certificate in the L2 operator norm, suitable
for the later operator-norm integral estimate. -/
theorem integrableOn_norm_integrand {β : ℝ} (hβ : 0 < β) (E : n → ℝ)
    (A : Matrix n n ℂ) : IntegrableOn (fun t ↦ ‖integrand β E A t‖) (Ioi 0) :=
  (integrableOn_integrand hβ E A).norm

end
end C113.ThermalMatrix
