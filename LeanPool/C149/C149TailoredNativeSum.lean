/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149TailoredWeights

/-! Exact budget and literal native output transport for weighted finite blocks. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder BigOperators
namespace C149.TailoredNativeSum
open C003B.BlockGap C149.DRE43ThresholdSupport C149.GeneralRateProfile
open C149.NativeBlockSum C149.NativeSumTransport C149.RepeatedDirectSum

variable {H I : Type*} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

/-- Record a feasible comparison and two rate generators attaining input `x` and output `y`. -/
structure Witness (tau : Matrix H H ℂ) (c alpha beta x y : ℝ) where
  /-- The label-zero comparison block, with `tau - C` supplying label one. -/
  C : Matrix H H ℂ
  /-- The full unitary frame for the label-zero generator on the helper space. -/
  F0 : Matrix.unitaryGroup H ℂ
  /-- The full unitary frame for the label-one generator on the helper space. -/
  F1 : Matrix.unitaryGroup H ℂ
  /-- The real rates of the label-zero generator in frame `F0`. -/
  g0 : H → ℝ
  /-- The real rates of the label-one generator in frame `F1`. -/
  g1 : H → ℝ
  feasible : Feasible tau alpha beta x C F0 F1 g0 g1
  input_eq : rTr (C*rateMatrix F0 g0)+rTr ((tau-C)*rateMatrix F1 g1)=x
  output_eq : physicalRateOutput C (tau-C) c beta F0 F1 g0 g1=y

omit [Fintype H] [DecidableEq H] [Fintype I] in
lemma block_posSemidef [Finite H] [Finite I]
    (A : I → Matrix H H ℂ) (hA : ∀ i, (A i).PosSemidef) :
    (Matrix.blockDiagonal A).PosSemidef := by
  classical
  let := Fintype.ofFinite H
  let := Fintype.ofFinite I
  rw [C003B.SpectralBlockTrace.blockDiagonal_spectral A (fun i => (hA i).isHermitian)]
  exact C003B.QuantumEntropy.spectralState_posSemidef _ _ (fun x => (hA x.2).eigenvalues_nonneg x.1)

/-- Scale the helper, comparison block, and input and output values, keeping the frames and
assigned rates fixed. -/
def witnessSmul (tau : Matrix H H ℂ) (c alpha beta x y scale : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1) (hs : 0 ≤ scale) (A : Witness tau c alpha beta x y) :
    Witness (scale • tau) c alpha beta (scale*x) (scale*y) := by
  refine ⟨scale • A.C,A.F0,A.F1,A.g0,A.g1,?_,?_,?_⟩
  · refine ⟨A.feasible.c0_pos.smul hs,?_,A.feasible.gamma0_nonneg,A.feasible.gamma1_nonneg,
      A.feasible.gamma0_cap,A.feasible.gamma1_cap,?_,?_⟩
    · rw [←smul_sub]; exact A.feasible.c1_pos.smul hs
    · simp only [Matrix.mul_smul,Matrix.smul_mul,A.feasible.compatible,smul_zero]
    · rw [←smul_sub,Matrix.smul_mul,Matrix.smul_mul,rTr_smul,rTr_smul,←mul_add,A.input_eq]
  · rw [←smul_sub,Matrix.smul_mul,Matrix.smul_mul,rTr_smul,rTr_smul,←mul_add,A.input_eq]
  · rw [←smul_sub,physicalRateOutput_smul _ _ scale c beta hc hc1,A.output_eq]

/-- A source tuple on each finite block supplies a genuine tuple on the
block helper. Input and output are the actual trace and spectral-integral sums. -/
def witnessSum (tau : I → Matrix H H ℂ) (c alpha beta : ℝ) (x y : I → ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1) (A : ∀ i, Witness (tau i) c alpha beta (x i) (y i)) :
    Witness (Matrix.blockDiagonal tau) c alpha beta (∑ i,x i) (∑ i,y i) := by
  let C := fun i => (A i).C
  let F0 := fun i => (A i).F0
  let F1 := fun i => (A i).F1
  let g0 := fun i => (A i).g0
  let g1 := fun i => (A i).g1
  have hsub : Matrix.blockDiagonal tau-Matrix.blockDiagonal C=
      Matrix.blockDiagonal (fun i => tau i-C i) := (Matrix.blockDiagonal_sub tau C).symm
  have hinput : rTr (Matrix.blockDiagonal C*rateMatrix (blockUnitary F0) (fun a => g0 a.2 a.1))+
      rTr ((Matrix.blockDiagonal tau-Matrix.blockDiagonal C)*
        rateMatrix (blockUnitary F1) (fun a => g1 a.2 a.1))=∑ i,x i := by
    rw [hsub,rateMatrix_blockUnitary,rateMatrix_blockUnitary,
      ←Matrix.blockDiagonal_mul,←Matrix.blockDiagonal_mul,rTr_blockDiagonal,rTr_blockDiagonal,
      ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact (A i).input_eq
  refine ⟨Matrix.blockDiagonal C,blockUnitary F0,blockUnitary F1,
    (fun a => g0 a.2 a.1),(fun a => g1 a.2 a.1),?_,hinput,?_⟩
  · refine ⟨block_posSemidef C (fun i => (A i).feasible.c0_pos),?_,
      (fun a => (A a.2).feasible.gamma0_nonneg a.1),
      (fun a => (A a.2).feasible.gamma1_nonneg a.1),
      (fun a => (A a.2).feasible.gamma0_cap a.1),
      (fun a => (A a.2).feasible.gamma1_cap a.1),?_,hinput.le⟩
    · rw [hsub]; exact block_posSemidef _ (fun i => (A i).feasible.c1_pos)
    · rw [rateMatrix_blockUnitary,rateMatrix_blockUnitary,
        ←Matrix.blockDiagonal_mul,←Matrix.blockDiagonal_mul]
      have he : (fun i => rateMatrix (F0 i) (g0 i)*tau i*rateMatrix (F1 i) (g1 i))=0 := by
        funext i; exact (A i).feasible.compatible
      rw [he,Matrix.blockDiagonal_zero]
  · rw [hsub,physicalRateOutput_blockUnitary C _ c beta hc hc1]
    apply Finset.sum_congr rfl
    intro i _
    exact (A i).output_eq

lemma witness_mem (tau : Matrix H H ℂ) (c alpha beta x y : ℝ)
    (A : Witness tau c alpha beta x y) : y∈rateValues tau c alpha beta x :=
  ⟨A.C,A.F0,A.F1,A.g0,A.g1,A.feasible,A.output_eq.symm⟩

end C149.TailoredNativeSum
