/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitComplexGeometry

/-!
Geometry and comparison mass for arbitrary complex singleton frames.
-/

@[expose] public section


noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace C149.GeneralQubitFrameGeometry
open C003B.BlockGap C149.DRE44OnePlane C149.OnePlaneScalar
open C149.DRE43Completion C149.DRE43ThresholdSupport C149.DRE43GramCompression
open C149.GeneralQubitComplexGeometry

theorem tau_diagonal (p q : ℝ) :
    tau p q=Matrix.diagonal (fun i : Fin 2 => if i=0 then (p:ℂ) else (q:ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tau,liftR,C149.DRE43LocalCandidate.dMat,Matrix.diagonal]

theorem mass_tau_singleton (p q : ℝ) (U : Matrix (Fin 2) (Fin 1) ℂ) :
    mass (tau p q) U=p*Complex.normSq (U 0 0)+q*Complex.normSq (U 1 0) := by
  rw [mass_eq_compressed_trace,tau_diagonal]
  simp [rTr,Matrix.trace,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem singleton_isometry_norm (U : Matrix (Fin 2) (Fin 1) ℂ) (hU : Uᴴ * U = 1) :
    Complex.normSq (U 0 0)+Complex.normSq (U 1 0)=1 := by
  have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => (M 0 0).re) hU
  simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,
    Complex.normSq_apply,pow_two] using h

theorem singleton_weighted_cross (p q : ℝ) (U V : Matrix (Fin 2) (Fin 1) ℂ)
    (h : Uᴴ * tau p q * V = 0) :
    (p:ℂ)*star (U 0 0)*(V 0 0)+(q:ℂ)*star (U 1 0)*(V 1 0)=0 := by
  have hh := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) h
  rw [tau_diagonal] at hh
  simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,
    mul_assoc,mul_comm,mul_left_comm] using hh

/-- The actual arbitrary complex singleton frames determine a source z,
including both equal-spectrum and unequal-spectrum helpers. -/
theorem singleton_source_geometry (p q : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (U V : Matrix (Fin 2) (Fin 1) ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hcross : Uᴴ * tau p q * V = 0) :
    let k := mass (tau p q) U
    let l := mass (tau p q) V
    let z := k+l
    0< k ∧ 0< l ∧ 4*p*q≤ z ∧ z≤1 ∧ k*l=p*q*z ∧
      Complex.normSq ((Uᴴ*V) 0 0)=1-z ∧ max k l=mPlus p q z := by
  simp only [mass_tau_singleton]
  have hh := weighted_unit_geometry p q (U 0 0) (U 1 0) (V 0 0) (V 1 0)
    hp hq hpq (singleton_isometry_norm U hU) (singleton_isometry_norm V hV)
    (singleton_weighted_cross p q U V hcross)
  simpa only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply] using hh

/-- Scalar inverse on a one-dimensional complex matrix space. -/
theorem singleton_inverse (d : ℝ) (hd : d ≠ 0) :
    ((d • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹)=
      d⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  apply Matrix.inv_eq_left_inv
  simp [smul_smul, hd]

/-- The exact inverse-dual mass for arbitrary comparison coherences. The
source z is the one derived from the genuine complex overlap. -/
theorem comparisonMass_singletons
    (C0 C1 : Matrix (Fin 2) (Fin 2) ℂ) (c z : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1) (hz : 0 ≤ z)
    (U V : Matrix (Fin 2) (Fin 1) ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hover : Complex.normSq ((Uᴴ * V) 0 0) = 1 - z) :
    comparisonMass C0 C1 c U V=
      C149.DRE43LocalPhysicalObjective.bValue c z*(mass C0 U+mass C1 V) := by
  let S := Uᴴ*V
  have hv : ((Uᴴ*V) 0 0)*star ((Uᴴ*V) 0 0)=((1-z:ℝ):ℂ) := by
    simpa only [Complex.star_def,Complex.mul_conj] using congrArg Complex.ofReal hover
  have hS0 : S*Sᴴ=(1-z) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    have hi : i=0 := Subsingleton.elim _ _
    have hj : j=0 := Subsingleton.elim _ _
    subst i; subst j
    simp only [Matrix.mul_apply,Fin.sum_univ_one,Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, ite_true]
    simp only [RCLike.real_smul_eq_coe_mul,mul_one]
    dsimp [S]
    convert hv using 1
    rfl
  have hS1 : Sᴴ*S=(1-z) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    have he : Sᴴ*S=S*Sᴴ := by
      ext i j
      fin_cases i; fin_cases j
      simp [Matrix.mul_apply,Matrix.conjTranspose_apply,mul_comm]
    rw [he,hS0]
  have hd : 0<1-c^2+c^2*z := by nlinarith [mul_nonneg (sq_nonneg c) hz]
  have hschur0 : (1 : Matrix (Fin 1) (Fin 1) ℂ)-c^2 • (S*Sᴴ)=
      (1-c^2+c^2*z) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hS0,smul_smul]
    module
  have hschur1 : (1 : Matrix (Fin 1) (Fin 1) ℂ)-c^2 • (Sᴴ*S)=
      (1-c^2+c^2*z) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hS1,smul_smul]
    module
  obtain ⟨hO0,hO1⟩ := overlap_contractions U V hU hV
  obtain ⟨hdiag0,hdiag1⟩ := C149.TwoEigenvalueBonus.dualGram_inverse_diagonals S c 1
    (by nlinarith) (by nlinarith) (by simpa [S] using hO0) (by simpa [S] using hO1)
  rw [hschur0,singleton_inverse _ hd.ne',smul_smul] at hdiag0
  rw [hschur1,singleton_inverse _ hd.ne',smul_smul] at hdiag1
  have hgram : gram c S=C149.TwoEigenvalueBonus.dualGram c S := rfl
  have hinv := Matrix.fromBlocks_toBlocks ((gram c S)⁻¹)
  rw [hgram,hdiag0,hdiag1] at hinv
  unfold comparisonMass
  change rTr (comparisonWeight C0 C1 U V*(gram c S)⁻¹)=_
  rw [hgram,←hinv]
  simp only [comparisonWeight,Matrix.fromBlocks_multiply,Matrix.mul_smul,
    Matrix.mul_one,Matrix.zero_mul,add_zero,zero_add,
    rTr_fromBlocks,rTr_smul,←mass_eq_compressed_trace]
  unfold C149.DRE43LocalPhysicalObjective.bValue
  simp only [div_eq_mul_inv]
  ring

end C149.GeneralQubitFrameGeometry
