/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Tactic
public import Mathlib.Analysis.Matrix.Normed

/-! Exp Spectral Mapping for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Matrix
namespace C153.ExpSpectralMapping
open scoped Norms.Operator
/-- The local operator-norm ring structure used in the matrix exponential. -/
local instance complexMatrixNormedRing (q : ℕ) : NormedRing (Matrix (Fin q) (Fin q) ℂ) :=
  Matrix.linftyOpNormedRing
/-- The local normed algebra of finite complex matrices over the complex scalars. -/
local instance complexMatrixNormedAlgebra (q : ℕ) :
    NormedAlgebra ℂ (Matrix (Fin q) (Fin q) ℂ) := Matrix.linftyOpNormedAlgebra

theorem matrix_exp_mulVec_eigen {q : ℕ} [_nonzero : NeZero q]
    (A : Matrix (Fin q) (Fin q) ℂ)
    (v : Fin q → ℂ) (lam : ℂ) (hv : A *ᵥ v = lam • v) :
    (NormedSpace.exp A) *ᵥ v = Complex.exp lam • v := by
  let L : Matrix (Fin q) (Fin q) ℂ →ₗ[ℂ] (Fin q → ℂ) :=
    (Matrix.mulVecBilin ℂ ℂ).flip v
  let LC : Matrix (Fin q) (Fin q) ℂ →L[ℂ] (Fin q → ℂ) :=
    L.toContinuousLinearMap
  have hp (n : ℕ) : (A ^ n) *ᵥ v = lam ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hv, smul_smul]
      simp [pow_succ, mul_comm]
  have hsum : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • A ^ n) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) A
  have hsums : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) * lam ^ n) := by
    simpa only [smul_eq_mul] using NormedSpace.expSeries_summable' (𝕂 := ℂ) lam
  calc
    (NormedSpace.exp A) *ᵥ v = LC (NormedSpace.exp A) := rfl
    _ = LC (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • A ^ n) := by
      rw [NormedSpace.exp_eq_tsum ℂ]
    _ = ∑' n : ℕ, LC (((n.factorial : ℂ)⁻¹) • A ^ n) := LC.map_tsum hsum
    _ = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹ * lam ^ n) • v := by
      congr 1
      funext n
      simp only [map_smul]
      change ((n.factorial : ℂ)⁻¹) • ((A ^ n) *ᵥ v) = _
      rw [hp n, smul_smul]
    _ = (∑' n : ℕ, ((n.factorial : ℂ)⁻¹ * lam ^ n)) • v :=
      hsums.tsum_smul_const v
    _ = Complex.exp lam • v := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
      simp only [smul_eq_mul]

theorem matrix_exp_root_lifts {q : ℕ} [NeZero q]
    (A : Matrix (Fin q) (Fin q) ℂ) (mu : ℂ)
    (hmu : mu ∈ (NormedSpace.exp A).charpoly.roots) :
    ∃ lam : ℂ, lam ∈ A.charpoly.roots ∧ Complex.exp lam = mu := by
  let E : Matrix (Fin q) (Fin q) ℂ := NormedSpace.exp A
  let F : Module.End ℂ (Fin q → ℂ) := Matrix.toLinAlgEquiv' A
  let G : Module.End ℂ (Fin q → ℂ) := Matrix.toLinAlgEquiv' E
  have hroot : E.charpoly.IsRoot mu :=
    (Polynomial.mem_roots (Matrix.charpoly_monic E).ne_zero).mp hmu
  have hmemE : mu ∈ spectrum ℂ E :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot
  have hmemG : mu ∈ spectrum ℂ G := by
    rw [show G = Matrix.toLinAlgEquiv' E from rfl, AlgEquiv.spectrum_eq]
    exact hmemE
  have hmuG : G.HasEigenvalue mu :=
    Module.End.hasEigenvalue_iff_mem_spectrum.mpr hmemG
  have hcommAE : Commute A E := (Commute.refl A).exp_right
  have hcommFG : Commute F G :=
    hcommAE.map (Matrix.toLinAlgEquiv' : Matrix (Fin q) (Fin q) ℂ ≃ₐ[ℂ] _)
  have hmap : ∀ x ∈ G.eigenspace mu, F x ∈ G.eigenspace mu :=
    Module.End.mapsTo_genEigenspace_of_comm hcommFG.symm mu 1
  have : Nontrivial (G.eigenspace mu) :=
    Submodule.nontrivial_iff_ne_bot.mpr hmuG
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue (F.restrict hmap)
  obtain ⟨x, hx⟩ := hlam.exists_hasEigenvector
  have hvne : (x : Fin q → ℂ) ≠ 0 := by simpa using hx.2
  have hvF : A *ᵥ (x : Fin q → ℂ) = lam • (x : Fin q → ℂ) := by
    have heq := congrArg (fun y : G.eigenspace mu => (y : Fin q → ℂ)) hx.apply_eq_smul
    simpa [F, Matrix.toLinAlgEquiv'_apply] using heq
  have hvG : E *ᵥ (x : Fin q → ℂ) = mu • (x : Fin q → ℂ) := by
    have heq := Module.End.mem_eigenspace_iff.mp x.property
    simpa [G, Matrix.toLinAlgEquiv'_apply] using heq
  have hmu_exp : Complex.exp lam = mu := by
    have hact : E *ᵥ (x : Fin q → ℂ) = Complex.exp lam • (x : Fin q → ℂ) :=
      matrix_exp_mulVec_eigen A (x : Fin q → ℂ) lam hvF
    exact (smul_left_injective ℂ hvne) (hact.symm.trans hvG)
  have hlamF : F.HasEigenvalue lam := by
    apply Module.End.hasEigenvalue_of_hasEigenvector
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hvne⟩
    simpa [F, Matrix.toLinAlgEquiv'_apply] using hvF
  have hmemF : lam ∈ spectrum ℂ F := hlamF.mem_spectrum
  have hmemA : lam ∈ spectrum ℂ A := by
    rw [← AlgEquiv.spectrum_eq
      (Matrix.toLinAlgEquiv' : Matrix (Fin q) (Fin q) ℂ ≃ₐ[ℂ] _) A]
    exact hmemF
  have hlamroot : A.charpoly.IsRoot lam :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mp hmemA
  exact ⟨lam, (Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).mpr hlamroot, hmu_exp⟩


end C153.ExpSpectralMapping
