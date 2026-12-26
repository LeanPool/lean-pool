/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.FixedHelperStrictRate
public import LeanPool.C149.C003B.BinaryPinchDPI

/-! # Fixed-helper relative entropy bounds for faithful inputs -/

@[expose] public section

noncomputable section
open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker Interval Matrix.Norms.L2Operator
namespace C149.PhysicalHS
open C003B C003B.ArithmeticResolvent C003B.UmegakiHessian
variable {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]

omit [Nonempty k] in
lemma faithfulBKM_nonneg {R X : Matrix (Q k) (Q k) ℂ}
    (hR : R.PosDef) (hX : X.IsHermitian) : 0 ≤ faithfulBKM R hR X := by
  rw [← integral_resolvent_trace R hR X]
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t ht
  have h := ((arithmetic_posDef hR ht.1 ht.2).inv.posSemidef.dotProduct_mulVec_nonneg (vec X))
  have hr := (Complex.nonneg_iff.mp h).1
  simpa only [inverse_arithmetic_pairing R hR t ht X hX, PositiveTrace.rTr] using hr

omit [Nonempty k] in
lemma faithful_equal_trace_entropy_nonneg {A B : Matrix (Q k) (Q k) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (htr : PositiveTrace.rTr (B - A) = 0) :
    0 ≤ QuantumEntropy.quantumRelEntropy B A := by
  rw [quantumRelEntropy_eq_weighted_integral_add_trace A B hA hB,htr,add_zero]
  apply intervalIntegral.integral_nonneg zero_le_one
  intro s hs
  have hP := affinePath_posDef A B hA hB s hs
  have h := faithfulBKM_nonneg hP (hB.isHermitian.sub hA.isHermitian)
  unfold faithfulBKM at h
  rw [← LogBanachIntegral.compactLogDerivative_apply _ hP] at h
  exact mul_nonneg (sub_nonneg.mpr hs.2) h

/-- The diagonal helper block at physical label `b`. -/
def physicalLabelBlock (R : Matrix (Fin 2 × k) (Fin 2 × k) ℂ) (b : Fin 2) :
    Matrix k k ℂ := R.submatrix (fun i => (b,i)) (fun i => (b,i))

omit [Fintype k] [DecidableEq k] [Nonempty k] in
lemma physicalLabelBlock_posDef {R : Matrix (Fin 2 × k) (Fin 2 × k) ℂ}
    (hR : R.PosDef) (b : Fin 2) : (physicalLabelBlock R b).PosDef :=
  hR.submatrix (by intro i j h; exact (Prod.mk.inj h).2)

omit [Fintype k] [DecidableEq k] [Nonempty k] in
lemma physicalLabelBlock_sum (R : Matrix (Fin 2 × k) (Fin 2 × k) ℂ) :
    physicalLabelBlock R 0 + physicalLabelBlock R 1 = TracialBinaryCQ.helperMarginal R := by
  ext i j
  simp [physicalLabelBlock,TracialBinaryCQ.helperMarginal,Fin.sum_univ_two]

omit [DecidableEq k] [Nonempty k] in
lemma physicalPinch_coordinates (R : Matrix (Fin 2 × k) (Fin 2 × k) ℂ) :
    labelReindex (reference (physicalLabelBlock R 0) (physicalLabelBlock R 1)) =
      TracialBinaryCQ.binaryPinch R := by
  ext ⟨b,i⟩ ⟨c,j⟩
  fin_cases b <;> fin_cases c <;>
    simp [labelReindex,labelCoordinates,Matrix.reindexAlgEquiv,Matrix.reindex,
      reference,physicalLabelBlock,TracialBinaryCQ.binaryPinch]

omit [Nonempty k] in
lemma physicalCQ_coordinates (R : Matrix (Fin 2 × k) (Fin 2 × k) ℂ)
    {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) :
    labelReindex (cqVectors v*
      reference (physicalLabelBlock R 0) (physicalLabelBlock R 1)*(cqVectors v)ᴴ) =
      TracialBinaryCQ.binaryCQAction physicalPureZero (physicalPureOne v) R := by
  have hv2 : v^2 ≤ 1 := by nlinarith
  rw [cq_congruence_reference _ _ v hv2]
  ext ⟨b,i⟩ ⟨c,j⟩
  fin_cases b <;> fin_cases c <;>
    simp [labelReindex,labelCoordinates,Matrix.reindexAlgEquiv,Matrix.reindex,
      physicalLabelBlock,TracialBinaryCQ.binaryCQAction,physicalPureZero,physicalPureOne,
      Complex.real_smul,mul_comm]

/-- DRE23's explicit dimension-free strict bound for arbitrary faithful input
matrices at one separately fixed faithful helper marginal, including coherent
label blocks. Pinching uses the independently proved actual entropy DPI. -/
theorem fixedHelper_faithful_explicit_rate {τ : Matrix k k ℂ}
    {R S : Matrix (Fin 2 × k) (Fin 2 × k) ℂ}
    (hτ : τ.PosDef) (hR : R.PosDef) (hS : S.PosDef)
    (hRτ : TracialBinaryCQ.helperMarginal R = τ)
    (hSτ : TracialBinaryCQ.helperMarginal S = τ)
    {m M c : ℝ} (hm : 0 < m) (hM : 0 < M) (hc : 0 < c) (hc1 : c < 1)
    (hlo : m • (1 : Matrix k k ℂ) ≤ τ) (hhi : τ ≤ M • (1 : Matrix k k ℂ)) :
    QuantumEntropy.quantumRelEntropy
      (TracialBinaryCQ.binaryCQAction physicalPureZero (physicalPureOne c) R)
      (TracialBinaryCQ.binaryCQAction physicalPureZero (physicalPureOne c) S) ≤
      (1-c^2/(2*(4*(M/m)^2-1+c^2))) * QuantumEntropy.quantumRelEntropy R S ∧
      1-c^2/(2*(4*(M/m)^2-1+c^2)) < 1 := by
  have hsumR := (physicalLabelBlock_sum R).trans hRτ
  have hsumS := (physicalLabelBlock_sum S).trans hSτ
  have hR0 := physicalLabelBlock_posDef hR 0
  have hR1 := physicalLabelBlock_posDef hR 1
  have hS0 := physicalLabelBlock_posDef hS 0
  have hS1 := physicalLabelBlock_posDef hS 1
  have hD := faithful_equal_trace_entropy_nonneg (reference_posDef hS0 hS1)
    (reference_posDef hR0 hR1) (reference_trace_eq_of_sum (hsumR.trans hsumS.symm))
  obtain ⟨hpin,hcoeff⟩ := fixedHelper_explicit_rate hτ hS0 hS1 hR0 hR1 hsumS hsumR
    hm hM hc hc1 hlo hhi hD
  rw [← labelReindex_quantumRelEntropy
      (cqOutput_posDef (reference_posDef hR0 hR1) hc.le hc1).isHermitian
      (cqOutput_posDef (reference_posDef hS0 hS1) hc.le hc1).isHermitian,
    ← labelReindex_quantumRelEntropy (reference_posDef hR0 hR1).isHermitian
      (reference_posDef hS0 hS1).isHermitian,
    physicalPinch_coordinates,physicalPinch_coordinates,
    physicalCQ_coordinates R hc.le hc1,physicalCQ_coordinates S hc.le hc1] at hpin
  have hK : 1 ≤ M/m := (le_div_iff₀ hm).mpr (by simpa using scalar_bounds_constants hlo hhi)
  have hK2 : 1 ≤ (M/m)^2 := by nlinarith
  have hd : 0 < 2*(4*(M/m)^2-1+c^2) := by nlinarith [sq_nonneg c]
  have hg : c^2/(2*(4*(M/m)^2-1+c^2)) < 1 := by
    apply (div_lt_iff₀ hd).mpr
    nlinarith [sq_nonneg c]
  exact ⟨hpin.trans (mul_le_mul_of_nonneg_left
    (BinaryPinchDPI.quantumRelEntropy_binaryPinch_le R S hR hS) (by linarith)),hcoeff⟩

end C149.PhysicalHS
