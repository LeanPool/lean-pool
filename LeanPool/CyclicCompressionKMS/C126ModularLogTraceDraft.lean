/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126QuantumEntropyProductDraft
public import LeanPool.CyclicCompressionKMS.C126VecTwoSidedProbe
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Algebra.Algebra.Spectrum.Pi

/-!
C126 / 017a: finite-spectrum logarithm and exact modular trace.
The full focused private module passed ordinary Lean and exact axiom audits,
followed by independent mathematical, source, and receipt review.
The modular matrix has the PLAIN transpose on the right-action inverse.
-/

@[expose] public section

noncomputable section
open Matrix C126QuantumEntropy
open scoped BigOperators ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
namespace C126ModularLogTraceDraft

variable {N : Type} [Fintype N] [DecidableEq N]

/-- All functions are continuous on a finite Hermitian matrix spectrum. -/
theorem matrix_spectrum_continuousOn (f : ℝ → ℝ) (X : Matrix N N ℂ) :
    ContinuousOn f (spectrum ℝ X) := X.finite_real_spectrum.continuousOn f

/-- The finite diagonal CFC formula uses no global continuity hypothesis. -/
theorem cfc_realDiagonal_finite (f : ℝ → ℝ) (v : N → ℝ) :
    cfc f (realDiagonal v) = realDiagonal (fun i => f (v i)) := by
  classical
  cases isEmpty_or_nonempty N with
  | inl h =>
    let := h
    exact Subsingleton.elim _ _
  | inr h =>
    let := h
    let : ContinuousFunctionalCalculus ℂ (N → ℂ) IsStarNormal :=
      IsStarNormal.instContinuousFunctionalCalculus
    let : ContinuousFunctionalCalculus ℝ (N → ℂ) IsSelfAdjoint :=
      IsSelfAdjoint.instContinuousFunctionalCalculus
    let vC : N → ℂ := fun i => (v i : ℂ)
    let φ : (N → ℂ) →⋆ₐ[ℂ] Matrix N N ℂ :=
      { Matrix.diagonalAlgHom ℂ with
        map_star' z := by
          ext i j
          by_cases h : i = j
          · subst j; simp
          · simp [h, Ne.symm h] }
    have hv : IsSelfAdjoint vC := by
      ext i
      simp [vC]
    have hfinite : (⋃ i : N, spectrum ℝ (vC i)).Finite := by
      apply Set.finite_iUnion
      intro i
      apply (Set.finite_singleton (v i)).subset
      simpa only [vC, Complex.coe_algebraMap] using
        (CFC.spectrum_algebraMap_subset (R := ℝ) (A := ℂ) (v i))
    have hfpi : ContinuousOn f (⋃ i : N, spectrum ℝ (vC i)) :=
      hfinite.continuousOn f
    have hfv : ContinuousOn f (spectrum ℝ vC) := by
      rwa [Pi.spectrum_eq]
    have hp : cfc f vC = fun i => (f (v i) : ℂ) := by
      rw [cfc_map_pi (S := ℂ) (p := IsSelfAdjoint) (q := fun _ => IsSelfAdjoint)
        f vC hfpi hv (by intro i; change star (vC i) = vC i; simp [vC])]
      funext i
      simpa only [vC, Complex.coe_algebraMap] using
        (cfc_algebraMap (R := ℝ) (A := ℂ) (p := IsSelfAdjoint) (v i) f)
    have hc : Continuous φ := by
      change Continuous (fun z : N → ℂ => Matrix.diagonal z)
      fun_prop
    have hm := StarAlgHomClass.map_cfc φ f vC hfv hc hv (hv.map φ)
    rw [hp] at hm
    exact hm.symm

/-- CFC naturality at any actual finite Hermitian unitary diagonalization. -/
theorem cfc_unitary_realDiagonal_finite
    (U : Matrix.unitaryGroup N ℂ) (v : N → ℝ) (f : ℝ → ℝ) :
    cfc f (Unitary.conjStarAlgAut ℂ (Matrix N N ℂ) U (realDiagonal v)) =
      Unitary.conjStarAlgAut ℂ (Matrix N N ℂ) U
        (realDiagonal (fun i => f (v i))) := by
  let φ := Unitary.conjStarAlgAut ℂ (Matrix N N ℂ) U
  have hc : Continuous φ := by
    change Continuous (fun Z : Matrix N N ℂ =>
      (U : Matrix N N ℂ) * Z * star (U : Matrix N N ℂ))
    fun_prop
  have hD := realDiagonal_isSelfAdjoint v
  have hm := StarAlgHomClass.map_cfc φ f (realDiagonal v)
    (matrix_spectrum_continuousOn f _) hc hD (hD.map φ)
  rw [cfc_realDiagonal_finite] at hm
  exact hm.symm

/-- Entrywise conjugation, packaged as a genuine unitary. -/
def conjugateUnitary (U : Matrix.unitaryGroup N ℂ) : Matrix.unitaryGroup N ℂ :=
  Matrix.UnitaryGroup.map_star U

@[simp] theorem conjugateUnitary_apply
    (U : Matrix.unitaryGroup N ℂ) (i j : N) :
    conjugateUnitary U i j = star (U i j) := rfl

@[simp] theorem conjugateUnitary_conjTranspose
    (U : Matrix.unitaryGroup N ℂ) :
    (conjugateUnitary U : Matrix N N ℂ)ᴴ = (U : Matrix N N ℂ)ᵀ := by
  ext i j
  simp [conjugateUnitary, Matrix.UnitaryGroup.map_star]

/-- Transposition conjugates the spectral basis while retaining real entries. -/
theorem transpose_unitary_realDiagonal
    (U : Matrix.unitaryGroup N ℂ) (v : N → ℝ) :
    (Unitary.conjStarAlgAut ℂ (Matrix N N ℂ) U (realDiagonal v))ᵀ =
      Unitary.conjStarAlgAut ℂ (Matrix N N ℂ) (conjugateUnitary U)
        (realDiagonal v) := by
  have hcoe : ((U : Matrix N N ℂ)ᴴ)ᵀ =
      (conjugateUnitary U : Matrix N N ℂ) := by
    ext i j
    exact (conjugateUnitary_apply U i j).symm
  simp only [Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose, Matrix.transpose_mul,
    conjugateUnitary_conjTranspose]
  change ((U : Matrix N N ℂ)ᴴ)ᵀ * ((realDiagonal v)ᵀ * (U : Matrix N N ℂ)ᵀ) =
    (conjugateUnitary U : Matrix N N ℂ) * realDiagonal v * (U : Matrix N N ℂ)ᵀ
  rw [show (realDiagonal v)ᵀ = realDiagonal v by simp [realDiagonal]]
  simp only [hcoe, Matrix.mul_assoc]

/-- The diagonal reciprocal is derived by multiplication, avoiding any
assumption that the inverse of a singular diagonal is coordinatewise. -/
theorem inverse_unitary_realDiagonal
    (U : Matrix.unitaryGroup N ℂ) (v : N → ℝ) (hv : ∀ i, v i ≠ 0) :
    (Unitary.conjStarAlgAut ℂ (Matrix N N ℂ) U (realDiagonal v))⁻¹ =
      Unitary.conjStarAlgAut ℂ (Matrix N N ℂ) U
        (realDiagonal (fun i => (v i)⁻¹)) := by
  apply Matrix.inv_eq_left_inv
  rw [← map_mul, ← map_one (Unitary.conjStarAlgAut ℂ (Matrix N N ℂ) U)]
  congr 1
  simp only [realDiagonal, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  apply congrArg (fun d : N → ℂ => Matrix.diagonal d)
  funext i
  change (((v i)⁻¹ : ℝ) : ℂ) * (v i : ℂ) = 1
  simp only [← Complex.ofReal_mul, inv_mul_cancel₀ (hv i), Complex.ofReal_one]

/-- Literal right-action modular matrix. -/
def modularMatrix (S R : Matrix N N ℂ) : Matrix (N × N) (N × N) ℂ :=
  (R⁻¹)ᵀ ⊗ₖ S

/-- The exact two-basis diagonalization, including the conjugated R basis. -/
theorem modular_diagonalization
    (R S : Matrix N N ℂ) (hR : R.PosDef) (hS : S.PosDef) :
    modularMatrix S R =
      Unitary.conjStarAlgAut ℂ (Matrix (N × N) (N × N) ℂ)
        (productUnitary (conjugateUnitary hR.isHermitian.eigenvectorUnitary)
          hS.isHermitian.eigenvectorUnitary)
        (realDiagonal (fun p : N × N =>
          (hR.isHermitian.eigenvalues p.1)⁻¹ * hS.isHermitian.eigenvalues p.2)) := by
  have hr : R = Unitary.conjStarAlgAut ℂ (Matrix N N ℂ)
      hR.isHermitian.eigenvectorUnitary (realDiagonal hR.isHermitian.eigenvalues) :=
    hR.isHermitian.spectral_theorem
  have hs : S = Unitary.conjStarAlgAut ℂ (Matrix N N ℂ)
      hS.isHermitian.eigenvectorUnitary (realDiagonal hS.isHermitian.eigenvalues) :=
    hS.isHermitian.spectral_theorem
  have hinv : R⁻¹ = Unitary.conjStarAlgAut ℂ (Matrix N N ℂ)
      hR.isHermitian.eigenvectorUnitary
        (realDiagonal (fun i => (hR.isHermitian.eigenvalues i)⁻¹)) :=
    (congrArg Inv.inv hr).trans
      (inverse_unitary_realDiagonal _ _ (fun i => ne_of_gt (hR.eigenvalues_pos i)))
  have ht := (congrArg Matrix.transpose hinv).trans
    (transpose_unitary_realDiagonal _ _)
  calc
    modularMatrix S R =
        (Unitary.conjStarAlgAut ℂ (Matrix N N ℂ)
          (conjugateUnitary hR.isHermitian.eigenvectorUnitary)
          (realDiagonal (fun i => (hR.isHermitian.eigenvalues i)⁻¹))) ⊗ₖ
        (Unitary.conjStarAlgAut ℂ (Matrix N N ℂ)
          hS.isHermitian.eigenvectorUnitary (realDiagonal hS.isHermitian.eigenvalues)) :=
      congrArg₂ (fun A B : Matrix N N ℂ => A ⊗ₖ B) ht hs
    _ = _ := kronecker_unitary_diagonalization _ _ _ _

/-- Matrix logarithm of the modular action. No commutation or trace normalization
is needed: the two independent eigenbases lie in distinct tensor factors. -/
theorem modular_log_eq
    (R S : Matrix N N ℂ) (hR : R.PosDef) (hS : S.PosDef) :
    CFC.log (modularMatrix S R) =
      (1 : Matrix N N ℂ) ⊗ₖ CFC.log S -
        (CFC.log R)ᵀ ⊗ₖ (1 : Matrix N N ℂ) := by
  let W := hR.isHermitian.eigenvectorUnitary
  let U := hS.isHermitian.eigenvectorUnitary
  let r := hR.isHermitian.eigenvalues
  let s := hS.isHermitian.eigenvalues
  let Q := productUnitary (conjugateUnitary W) U
  let φ := Unitary.conjStarAlgAut ℂ (Matrix (N × N) (N × N) ℂ) Q
  have hlogr : CFC.log R =
      Unitary.conjStarAlgAut ℂ (Matrix N N ℂ) W
        (realDiagonal (fun i => Real.log (r i))) := by
    change cfc Real.log R = _
    nth_rw 1 [hR.isHermitian.spectral_theorem]
    exact cfc_unitary_realDiagonal_finite _ _ _
  have hlogs : CFC.log S =
      Unitary.conjStarAlgAut ℂ (Matrix N N ℂ) U
        (realDiagonal (fun i => Real.log (s i))) := by
    change cfc Real.log S = _
    nth_rw 1 [hS.isHermitian.spectral_theorem]
    exact cfc_unitary_realDiagonal_finite _ _ _
  have hleft : CFC.log (modularMatrix S R) =
      φ (realDiagonal (fun p : N × N => Real.log (s p.2) - Real.log (r p.1))) := by
    change cfc Real.log (modularMatrix S R) = _
    rw [modular_diagonalization R S hR hS,
      cfc_unitary_realDiagonal_finite]
    congr 2
    funext p
    rw [Real.log_mul (inv_ne_zero (ne_of_gt (hR.eigenvalues_pos p.1)))
        (ne_of_gt (hS.eigenvalues_pos p.2)), Real.log_inv]
    ring
  have hfirst : (1 : Matrix N N ℂ) ⊗ₖ CFC.log S =
      φ (realDiagonal (fun p : N × N => Real.log (s p.2))) := by
    rw [hlogs]
    have h := kronecker_unitary_diagonalization (conjugateUnitary W) U
      (fun _ => (1 : ℝ)) (fun i => Real.log (s i))
    simpa only [realDiagonal, Complex.ofReal_one, Matrix.diagonal_one, map_one, one_mul] using h
  have hsecond : (CFC.log R)ᵀ ⊗ₖ (1 : Matrix N N ℂ) =
      φ (realDiagonal (fun p : N × N => Real.log (r p.1))) := by
    rw [hlogr, transpose_unitary_realDiagonal]
    have h := kronecker_unitary_diagonalization (conjugateUnitary W) U
      (fun i => Real.log (r i)) (fun _ => (1 : ℝ))
    simpa only [realDiagonal, Complex.ofReal_one, Matrix.diagonal_one, map_one, mul_one] using h
  rw [hleft, hfirst, hsecond, ← map_sub]
  congr 1
  ext p q
  by_cases hpq : p = q
  · subst q
    simp [realDiagonal, Matrix.diagonal]
  · simp [realDiagonal, Matrix.diagonal, hpq]

/-- Exact complex trace endpoint for arbitrary strictly positive R,S. -/
theorem modular_log_trace
    (R S : Matrix N N ℂ) (hR : R.PosDef) (hS : S.PosDef) :
    star (Matrix.vec (CFC.sqrt R)) ⬝ᵥ
        (CFC.log (modularMatrix S R) *ᵥ Matrix.vec (CFC.sqrt R)) =
      Matrix.trace (R * CFC.log S) - Matrix.trace (R * CFC.log R) := by
  let P := CFC.sqrt R
  have hP : Pᴴ = P := (CFC.sqrt_nonneg R).isSelfAdjoint
  have hP2 : P * P = R := CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg
  rw [modular_log_eq R S hR hS, Matrix.sub_mulVec, dotProduct_sub]
  have hfirst : star (Matrix.vec P) ⬝ᵥ
      (((1 : Matrix N N ℂ) ⊗ₖ CFC.log S) *ᵥ Matrix.vec P) =
      Matrix.trace (R * CFC.log S) := by
    rw [show ((1 : Matrix N N ℂ) ⊗ₖ CFC.log S) *ᵥ Matrix.vec P =
      Matrix.vec (CFC.log S * P * 1) by
        simpa only [C126VecTwoSidedProbe.twoSided, Matrix.transpose_one] using
          C126VecTwoSidedProbe.vec_two_sided (CFC.log S) 1 P]
    rw [Matrix.mul_one, Matrix.star_vec_dotProduct_vec, hP,
      ← Matrix.mul_assoc, Matrix.trace_mul_cycle, hP2]
  have hsecond : star (Matrix.vec P) ⬝ᵥ
      (((CFC.log R)ᵀ ⊗ₖ (1 : Matrix N N ℂ)) *ᵥ Matrix.vec P) =
      Matrix.trace (R * CFC.log R) := by
    rw [show ((CFC.log R)ᵀ ⊗ₖ (1 : Matrix N N ℂ)) *ᵥ Matrix.vec P =
      Matrix.vec (1 * P * CFC.log R) from
        C126VecTwoSidedProbe.vec_two_sided 1 (CFC.log R) P]
    rw [Matrix.one_mul, Matrix.star_vec_dotProduct_vec, hP, ← Matrix.mul_assoc, hP2]
  exact congrArg₂ (· - ·) hfirst hsecond

end C126ModularLogTraceDraft
