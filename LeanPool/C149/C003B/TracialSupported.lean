/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C003B.TracialAllState

/-!
# Support preservation for the tracial binary CQ channel

We derive finite-dimensional Loewner comparison from vanishing kernel leakage and use it
to prove that the binary CQ channel preserves support.
-/

@[expose] public section

noncomputable section
open Matrix Unitary Filter
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator Topology
namespace C003B.TracialAllState
open QuantumEntropy PositiveTrace TracialBinaryCQ BinaryPinchDPI SupportedRegularization
open C149.SchurGraph C149.SingularLogLeakage C149.GraphEntropyExpansion
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

omit [DecidableEq n] in
/-- Zero positive trace pairing is genuine product annihilation. -/
lemma mul_eq_zero_of_trace_pairing_zero {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hz : (trace (A * B)).re = 0) : A * B = 0 := by
  classical
  let U := CFC.sqrt A
  let V := CFC.sqrt B
  have hU : Uᴴ = U := (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  have hV : Vᴴ = V := (CFC.sqrt_nonneg B).posSemidef.isHermitian.eq
  have hUU : U*U = A := by simpa [U,pow_two] using CFC.sq_sqrt A
  have hVV : V*V = B := by simpa [V,pow_two] using CFC.sq_sqrt B
  have ht : trace ((U*V)ᴴ*(U*V)) = trace (A*B) := by
    calc
      _ = trace (V*(U*U)*V) := by rw [conjTranspose_mul,hU,hV]; simp only [mul_assoc]
      _ = trace (V*A*V) := by rw [hUU]
      _ = trace (A*B) := by rw [trace_mul_cycle,hVV,trace_mul_comm]
  have hpos := posSemidef_conjTranspose_mul_self (U*V)
  have hzero : trace ((U*V)ᴴ*(U*V)) = 0 := by
    apply Complex.ext
    · simpa only [ht,Complex.zero_re] using hz
    · exact (Complex.nonneg_iff.mp hpos.trace_nonneg).2.symm
  have hUV : U*V = 0 := trace_conjTranspose_mul_self_eq_zero_iff.mp hzero
  calc
    A*B = U*(U*V)*V := by rw [← hUU,← hVV]; simp only [mul_assoc]
    _ = 0 := by rw [hUV,mul_zero,zero_mul]

lemma kernelSupported_mul {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hs : KernelSupported A B hB) : A*K hB.isHermitian = 0 :=
  mul_eq_zero_of_trace_pairing_zero hA (K_posSemidef hB.isHermitian) hs

/-- In finite dimension zero kernel leakage gives a finite positive Loewner
comparison, derived from the actual positive spectral floor of the reference. -/
theorem kernelSupported_exists_le_smul {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hs : KernelSupported A B hB) :
    ∃ c : ℝ, 0 ≤ c ∧ A ≤ c • B := by
  have hAK := kernelSupported_mul hA hB hs
  have hKA : K hB.isHermitian*A = 0 := by
    have h := congrArg Matrix.conjTranspose hAK
    simpa only [conjTranspose_mul,hA.isHermitian.eq,K_hermitian,conjTranspose_zero] using h
  have hP : (1-K hB.isHermitian)*(1-K hB.isHermitian) = 1-K hB.isHermitian := by
    noncomm_ring [K_idempotent hB.isHermitian]
  have hPA : (1-K hB.isHermitian)*A*(1-K hB.isHermitian) = A := by
    simp only [sub_mul,mul_sub,one_mul,mul_one,hAK,hKA,sub_zero]
  have hbound : A ≤ ‖A‖ • (1-K hB.isHermitian) := by
    have h := CStarAlgebra.star_right_conjugate_le_norm_smul
      (1-K hB.isHermitian) A hA.isHermitian.isSelfAdjoint
    simpa only [star_eq_conjTranspose,conjTranspose_sub,conjTranspose_one,K_hermitian,
      hPA,hP] using h
  obtain ⟨δ,hδ,hgap⟩ := psd_exists_spectral_floor hB
  have hproj : cfc (fun x : ℝ => 1-kernelIndicator x) B = 1-K hB.isHermitian := by
    simpa using cfc_kernel_upper hB.isHermitian 0 1
  have hid : cfc (fun x : ℝ => δ⁻¹*x) B = δ⁻¹ • B :=
    cfc_smul_id δ⁻¹ B hB.isHermitian.isSelfAdjoint
  have hfloor : 1-K hB.isHermitian ≤ δ⁻¹ • B := by
    rw [← hproj,← hid]
    apply (cfc_le_iff _ _ B (B.finite_real_spectrum.continuousOn _)
      (B.finite_real_spectrum.continuousOn _) hB.isHermitian.isSelfAdjoint).mpr
    intro x hx
    by_cases hz : x = 0
    · simp [hz,kernelIndicator]
    · simp only [kernelIndicator,hz,ite_false,sub_zero]
      rw [mul_comm,← div_eq_mul_inv]
      exact (le_div_iff₀ hδ).mpr (by simpa using hgap x hx hz)
  refine ⟨‖A‖*δ⁻¹,mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hδ.le),?_⟩
  exact hbound.trans (by simpa only [smul_smul] using
    smul_le_smul_of_nonneg_left hfloor (norm_nonneg A))

lemma kernelSupported_of_le_smul {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {c : ℝ} (hle : A ≤ c • B) :
    KernelSupported A B hB := by
  have hlo := trace_pairing_nonneg hA (K_posSemidef hB.isHermitian)
  have hhi := trace_pairing_mono (K_posSemidef hB.isHermitian) hle
  have hz : trace (K hB.isHermitian*(c • B)) = 0 := by
    rw [Matrix.mul_smul,K_mul_F,smul_zero,trace_zero]
  rw [hz,trace_mul_comm] at hhi
  exact le_antisymm hhi hlo

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
lemma binaryCQAction_eq_blocks (τ₀ τ₁ : Matrix m m ℂ)
    (R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) :
    binaryCQAction τ₀ τ₁ R = τ₀ ⊗ₖ labelBlock R 0 + τ₁ ⊗ₖ labelBlock R 1 := by
  ext i j
  simp only [binaryCQAction,labelBlock,submatrix_apply,Matrix.add_apply,kroneckerMap_apply]
  ring
omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
lemma binaryCQAction_posSemidef {τ₀ τ₁ : Matrix m m ℂ}
    (hτ₀ : τ₀.PosSemidef) (hτ₁ : τ₁.PosSemidef)
    {R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ} (hR : R.PosSemidef) :
    (binaryCQAction τ₀ τ₁ R).PosSemidef := by
  rw [binaryCQAction_eq_blocks]
  exact (hτ₀.kronecker (labelBlock_posSemidef hR 0)).add
    (hτ₁.kronecker (labelBlock_posSemidef hR 1))
omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
lemma binaryCQAction_add (τ₀ τ₁ : Matrix m m ℂ)
    (R S : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) :
    binaryCQAction τ₀ τ₁ (R+S) = binaryCQAction τ₀ τ₁ R + binaryCQAction τ₀ τ₁ S := by
  ext i j
  simp [binaryCQAction,add_mul]
  ring
omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
lemma binaryCQAction_smul (τ₀ τ₁ : Matrix m m ℂ) (c : ℝ)
    (R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) :
    binaryCQAction τ₀ τ₁ (c • R) = c • binaryCQAction τ₀ τ₁ R := by
  ext i j
  simp [binaryCQAction,Complex.real_smul]
  ring
omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
lemma binaryCQAction_sub (τ₀ τ₁ : Matrix m m ℂ)
    (R S : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) :
    binaryCQAction τ₀ τ₁ (R-S) = binaryCQAction τ₀ τ₁ R - binaryCQAction τ₀ τ₁ S := by
  ext i j
  simp [binaryCQAction,sub_mul]
  ring
omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
lemma binaryCQAction_mono {τ₀ τ₁ : Matrix m m ℂ}
    (hτ₀ : τ₀.PosSemidef) (hτ₁ : τ₁.PosSemidef)
    {R S : Matrix (Fin 2 × n) (Fin 2 × n) ℂ} (hle : R ≤ S) :
    binaryCQAction τ₀ τ₁ R ≤ binaryCQAction τ₀ τ₁ S := by
  have h := binaryCQAction_posSemidef hτ₀ hτ₁ (Matrix.le_iff.mp hle)
  rw [binaryCQAction_sub] at h
  exact Matrix.le_iff.mpr h

/-- Actual output support preservation for the literal binary CQ channel,
proved by positivity and finite-dimensional input support comparison. -/
theorem binaryCQAction_kernelSupported {τ₀ τ₁ : Matrix m m ℂ}
    (hτ₀ : τ₀.PosSemidef) (hτ₁ : τ₁.PosSemidef)
    {R S : Matrix (Fin 2 × n) (Fin 2 × n) ℂ}
    (hR : R.PosSemidef) (hS : S.PosSemidef) (hs : KernelSupported R S hS) :
    KernelSupported (binaryCQAction τ₀ τ₁ R) (binaryCQAction τ₀ τ₁ S)
      (binaryCQAction_posSemidef hτ₀ hτ₁ hS) := by
  obtain ⟨c,hc,hle⟩ := kernelSupported_exists_le_smul hR hS hs
  apply kernelSupported_of_le_smul (binaryCQAction_posSemidef hτ₀ hτ₁ hR)
    (binaryCQAction_posSemidef hτ₀ hτ₁ hS)
  simpa only [binaryCQAction_smul] using binaryCQAction_mono hτ₀ hτ₁ hle

end C003B.TracialAllState
