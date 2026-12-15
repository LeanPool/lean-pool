/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DRE26InputLayer
public import LeanPool.C149.C149.DRE26PhysicalLayer
public import LeanPool.C149.C149.ProfileRelativeEntropy
public import LeanPool.C149.C149.GraphEntropyExpansion

/-! Finite physical entropy cancellation in DRE26 (13). Development source. -/

@[expose] public section


noncomputable section
open Matrix Filter C003B.QuantumEntropy C003B.PositiveTrace
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.L2Operator

namespace C149.DRE26EntropyCancellation
open C149.PhysicalHS C149.ProfileRelativeEntropy C149.ProfileIntegral
variable {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]

/-- Repeat a helper matrix on both classical diagonal blocks. -/
def repeatHelper : Matrix k k ℂ →⋆ₐ[ℂ] Matrix (Q k) (Q k) ℂ where
  toFun H := reference H H
  map_zero' := by simp [reference]
  map_one' := by simp [reference]
  map_add' H J := by ext i j; cases i <;> cases j <;> simp [reference]
  map_mul' H J := by simp [reference, fromBlocks_multiply]
  commutes' z := by
    ext i j
    cases i <;> cases j <;> simp [reference, Matrix.algebraMap_eq_diagonal, Matrix.diagonal]
  map_star' H := by simp [reference, fromBlocks_conjTranspose, star_eq_conjTranspose]

omit [Nonempty k] in
lemma matrixLog_repeat {τ : Matrix k k ℂ} (hτ : τ.IsHermitian) :
    matrixLog (reference τ τ) = reference (matrixLog τ) (matrixLog τ) := by
  have hc : Continuous (repeatHelper (k:=k)) :=
    repeatHelper.toLinearMap.continuous_of_finiteDimensional
  have hs : IsSelfAdjoint (repeatHelper τ) := by
    change star (repeatHelper τ) = repeatHelper τ
    rw [← map_star, hτ.isSelfAdjoint.star_eq]
  exact (StarAlgHomClass.map_cfc repeatHelper Real.log τ
    (τ.finite_real_spectrum.continuousOn Real.log) hc hτ.isSelfAdjoint hs).symm

omit [DecidableEq k] [Nonempty k] in
lemma input_pairing_repeat (C₀ C₁ H : Matrix k k ℂ) :
    rTr (reference C₀ C₁ * reference H H) = rTr ((C₀+C₁)*H) := by
  simp [reference, fromBlocks_multiply, rTr, trace_fromBlocks, add_mul, trace_add]

omit [Nonempty k] in
lemma output_pairing_repeat (C₀ C₁ H : Matrix k k ℂ) (c : ℝ) (hc2 : c ^ 2 ≤ 1) :
    rTr ((cqVectors c * reference C₀ C₁ * (cqVectors c)ᴴ) * reference H H) =
      rTr ((C₀+C₁)*H) := by
  rw [cq_congruence_reference C₀ C₁ c hc2]
  simp only [reference, fromBlocks_multiply, mul_zero, add_zero, zero_add,
    trace_fromBlocks, rTr, Matrix.trace_smul, Matrix.smul_mul,
    Complex.add_re, Complex.smul_re]
  rw [show (C₀ + c^2 • C₁) * H = C₀*H + c^2 • (C₁*H) by
    rw [add_mul, Matrix.smul_mul]]
  simp only [Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.smul_re,
    add_mul]
  ring

omit [Nonempty k] in
/-- The separable physical output is dominated by the repeated helper,
including singular comparison blocks and arbitrary finite helper rank. -/
theorem physical_output_le_repeat
    (C₀ C₁ τ : Matrix k k ℂ) (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hsum : C₀ + C₁ = τ) (c : ℝ) (hc2 : c ^ 2 ≤ 1) :
    cqVectors c * reference C₀ C₁ * (cqVectors c)ᴴ ≤ reference τ τ := by
  let W : Matrix (Q k) (Q k) ℂ := C149.PhysicalHS.flip * cqVectors (-c)
  have hp := (reference_posSemidef hC₀ hC₁).mul_mul_conjTranspose_same W
  have heq : reference τ τ - cqVectors c * reference C₀ C₁ * (cqVectors c)ᴴ =
      W * reference C₀ C₁ * Wᴴ := by
    rw [show W * reference C₀ C₁ * Wᴴ = C149.PhysicalHS.flip *
        (cqVectors (-c) * reference C₀ C₁ * (cqVectors (-c))ᴴ) * C149.PhysicalHS.flipᴴ by
      simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]]
    rw [cq_congruence_reference C₀ C₁ (-c) (by simpa using hc2),
      cq_congruence_reference C₀ C₁ c hc2]
    simp only [C149.PhysicalHS.flip, fromBlocks_conjTranspose, conjTranspose_zero,
      conjTranspose_one, fromBlocks_multiply, zero_mul, mul_zero, one_mul, mul_one, zero_add,
      add_zero, neg_sq, neg_mul, reference, ← hsum]
    rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    congr 1 <;> module
  exact Matrix.le_iff.mpr (heq.symm ▸ hp)

lemma faithful_entropy_ge_crossEntropy {a : Type*} [Fintype a] [DecidableEq a]
    {R H : Matrix a a ℂ} (hR : R.PosDef) (hle : R ≤ H) :
    matrixCrossEntropy H R ≤ matrixEntropy R := by
  have hlog : matrixLog R ≤ matrixLog H := CFC.log_le_log hle hR.isStrictlyPositive
  have hp := trace_mul_nonneg hR.posSemidef (Matrix.le_iff.mp hlog)
  simp only [matrixLog, Matrix.mul_sub, rTr_sub] at hp
  change -rTr (R*cfc Real.log H) ≤ -rTr (R*cfc Real.log R)
  linarith

omit [Nonempty k] in
theorem faithful_input_entropy_lower
    (C₀ C₁ τ : Matrix k k ℂ) (hC₀ : C₀.PosDef) (hC₁ : C₁.PosDef)
    (hτ : τ.PosDef) (hsum : C₀ + C₁ = τ) :
    matrixEntropy τ ≤ matrixEntropy (reference C₀ C₁) := by
  have hle : reference C₀ C₁ ≤ reference τ τ := by
    apply reference_order
    · rw [← hsum]; exact le_add_of_nonneg_right hC₁.posSemidef.nonneg
    · rw [← hsum]; exact le_add_of_nonneg_left hC₀.posSemidef.nonneg
  have h := faithful_entropy_ge_crossEntropy (reference_posDef hC₀ hC₁) hle
  change -rTr (reference C₀ C₁ * matrixLog (reference τ τ)) ≤ _ at h
  rw [matrixLog_repeat hτ.isHermitian, input_pairing_repeat, hsum] at h
  exact h

omit [Nonempty k] in
theorem faithful_output_entropy_lower
    (C₀ C₁ τ : Matrix k k ℂ) (hC₀ : C₀.PosDef) (hC₁ : C₁.PosDef)
    (hτ : τ.PosDef) (hsum : C₀ + C₁ = τ)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    matrixEntropy τ ≤ matrixEntropy (cqVectors c * reference C₀ C₁ * (cqVectors c)ᴴ) := by
  have hc2 : c^2 ≤ 1 := by nlinarith
  have h := faithful_entropy_ge_crossEntropy
    (cqOutput_posDef (reference_posDef hC₀ hC₁) hc.le hc1)
    (physical_output_le_repeat C₀ C₁ τ hC₀.posSemidef hC₁.posSemidef hsum c hc2)
  change -rTr ((cqVectors c * reference C₀ C₁ * (cqVectors c)ᴴ) *
    matrixLog (reference τ τ)) ≤ _ at h
  rw [matrixLog_repeat hτ.isHermitian, output_pairing_repeat C₀ C₁ _ c hc2, hsum] at h
  exact h

omit [Nonempty k] in
theorem helper_entropy_lower
    (τ : Matrix k k ℂ) (hτ : τ.PosDef) (hτTr : rTr τ = 1)
    (M : ℝ) (_hM : 0 < M) (hhi : τ ≤ M • (1 : Matrix k k ℂ)) :
    -Real.log M ≤ matrixEntropy τ := by
  have h := faithful_entropy_ge_crossEntropy hτ hhi
  have hlog : matrixLog (M • (1 : Matrix k k ℂ)) =
      Real.log M • (1 : Matrix k k ℂ) := by
    simpa only [matrixLog, Algebra.algebraMap_eq_smul_one] using
      (cfc_algebraMap (A := Matrix k k ℂ) M Real.log)
  change -rTr (τ*matrixLog (M • (1 : Matrix k k ℂ))) ≤ _ at h
  rw [hlog, Matrix.mul_smul, Matrix.mul_one, rTr_real_smul, hτTr, mul_one] at h
  exact h

/-- Common faithful noise on each helper block, normalized with the same scalar.
This approximation preserves the helper exactly. -/
def regularizedBlock {a : Type*}
    (A C : Matrix a a ℂ) (t : ℝ) : Matrix a a ℂ :=
  (1+t)⁻¹ • (C+t • A)

lemma regularizedBlock_posDef {a : Type*}
    (A C : Matrix a a ℂ) (hA : A.PosDef) (hC : C.PosSemidef)
    (t : ℝ) (ht : 0 < t) : (regularizedBlock A C t).PosDef := by
  have hp : (C+t • A).PosDef := by
    simpa only [add_comm] using (hA.smul ht).add_posSemidef hC
  exact hp.smul (inv_pos.mpr (by linarith))

omit [Fintype k] [DecidableEq k] [Nonempty k] in
lemma regularizedBlock_sum (A B C₀ C₁ τ : Matrix k k ℂ)
    (hS : A + B = τ) (hC : C₀ + C₁ = τ) (t : ℝ) (ht : 1 + t ≠ 0) :
    regularizedBlock A C₀ t + regularizedBlock B C₁ t = τ := by
  calc
    _ = (1+t)⁻¹ • ((C₀+C₁)+t • (A+B)) := by
      simp only [regularizedBlock, smul_add]
      module
    _ = (1+t)⁻¹ • ((1+t) • τ) := by rw [hC,hS,add_smul,one_smul]
    _ = τ := by rw [smul_smul,inv_mul_cancel₀ ht,one_smul]

omit [Fintype k] [DecidableEq k] [Nonempty k] in
lemma reference_regularizedBlock (A B C₀ C₁ : Matrix k k ℂ) (t : ℝ) :
    reference (regularizedBlock A C₀ t) (regularizedBlock B C₁ t) =
      regularizedBlock (reference A B) (reference C₀ C₁) t := by
  ext i j
  cases i <;> cases j <;> simp [reference, regularizedBlock]

lemma regularizedBlock_tendsto {a : Type*}
    (A C : Matrix a a ℂ) :
    Tendsto (regularizedBlock A C) (𝓝 (0 : ℝ)) (𝓝 C) := by
  have hc : ContinuousAt (regularizedBlock A C) (0 : ℝ) := by
    unfold regularizedBlock
    fun_prop (disch := norm_num)
  simpa [regularizedBlock] using hc.tendsto

lemma matrixEntropy_tendsto {a : Type*} [Fintype a] [DecidableEq a]
    {ι : Type*} {l : Filter ι} {R : ι → Matrix a a ℂ} {R₀ : Matrix a a ℂ}
    (hR : Tendsto R l (𝓝 R₀)) (hRH : ∀ i, (R i).IsHermitian)
    (hR₀ : R₀.IsHermitian) :
    Tendsto (fun i => matrixEntropy (R i)) l (𝓝 (matrixEntropy R₀)) := by
  simpa only [matrixEntropy, matrixCrossEntropy, rTr, CFC.log] using
    (C149.GraphEntropyExpansion.tendsto_entropy_trace hR hRH hR₀).neg

omit [Nonempty k] in
/-- All three common-helper entropy inequalities for a possibly singular
comparison, proved by faithful approximation preserving the helper. -/
theorem physical_entropy_bounds
    (A B C₀ C₁ τ : Matrix k k ℂ) (hA : A.PosDef) (hB : B.PosDef)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hS : A + B = τ) (hC : C₀ + C₁ = τ) (hτTr : rTr τ = 1)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    matrixEntropy τ ≤ matrixEntropy (reference C₀ C₁) ∧
      matrixEntropy (reference C₀ C₁) ≤ matrixEntropy τ+Real.log 2 ∧
      matrixEntropy τ ≤ matrixEntropy (cqVectors c * reference C₀ C₁ * (cqVectors c)ᴴ) := by
  have hτ : τ.PosDef := hS ▸ hA.add_posSemidef hB.posSemidef
  let D₀ := regularizedBlock A C₀
  let D₁ := regularizedBlock B C₁
  let l : Filter ℝ := 𝓝[Set.Ioi 0] 0
  have hD₀ (t : ℝ) (ht : 0<t) : (D₀ t).PosDef := regularizedBlock_posDef A C₀ hA hC₀ t ht
  have hD₁ (t : ℝ) (ht : 0<t) : (D₁ t).PosDef := regularizedBlock_posDef B C₁ hB hC₁ t ht
  have hDsum (t : ℝ) (ht : 0<t) : D₀ t+D₁ t=τ :=
    regularizedBlock_sum A B C₀ C₁ τ hS hC t (ne_of_gt (by linarith))
  have hDTr (t : ℝ) (ht : 0<t) : rTr (reference (D₀ t) (D₁ t))=1 := by
    simpa only [rTr,reference,trace_fromBlocks,← Matrix.trace_add,hDsum t ht] using hτTr
  have hInput : Tendsto (fun t => reference (D₀ t) (D₁ t)) (𝓝 0)
      (𝓝 (reference C₀ C₁)) := by
    simp_rw [D₀,D₁,reference_regularizedBlock]
    exact regularizedBlock_tendsto _ _
  have hInputH (t : ℝ) : (reference (D₀ t) (D₁ t)).IsHermitian := by
    dsimp only [D₀,D₁]
    rw [reference_regularizedBlock]
    exact ((reference_posSemidef hC₀ hC₁).isHermitian.add
      ((reference_posDef hA hB).isHermitian.smul (IsSelfAdjoint.all t))).smul (IsSelfAdjoint.all _)
  have hIn := (matrixEntropy_tendsto hInput hInputH
    (reference_posSemidef hC₀ hC₁).isHermitian).mono_left (nhdsWithin_le_nhds : l ≤ 𝓝 (0:ℝ))
  have hOutput : Tendsto (fun t => cqVectors c * reference (D₀ t) (D₁ t) * (cqVectors c)ᴴ)
      (𝓝 0) (𝓝 (cqVectors c * reference C₀ C₁ * (cqVectors c)ᴴ)) :=
    (tendsto_const_nhds.mul hInput).mul tendsto_const_nhds
  have hOutputH (t : ℝ) :
      (cqVectors c * reference (D₀ t) (D₁ t) * (cqVectors c)ᴴ).IsHermitian :=
    isHermitian_mul_mul_conjTranspose _ (hInputH t)
  have hOut := (matrixEntropy_tendsto hOutput hOutputH
    ((reference_posSemidef hC₀ hC₁).mul_mul_conjTranspose_same (cqVectors c)).isHermitian).mono_left
      (nhdsWithin_le_nhds : l ≤ 𝓝 (0:ℝ))
  refine ⟨ge_of_tendsto hIn ?_, le_of_tendsto hIn ?_, ge_of_tendsto hOut ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact faithful_input_entropy_lower _ _ τ (hD₀ t ht) (hD₁ t ht) hτ (hDsum t ht)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact commonMarginal_entropy_bound τ _ _ hτ (hD₀ t ht) (hD₁ t ht) (hDsum t ht) (hDTr t ht)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact faithful_output_entropy_lower _ _ τ (hD₀ t ht) (hD₁ t ht) hτ (hDsum t ht) c hc hc1

/-- The literal source sharp-slope coefficient has the needed positive range,
including the perfectly conditioned helper K=1. -/
lemma source_coefficient_range (c K : ℝ) (hc : 0 < c) (hc1 : c < 1) (hK : 1 ≤ K) :
    let r := (K-1)/(K+1)
    let b := (1-c^2)/(1-c^2*r^2)
    0<b ∧ b ≤ 1 := by
  intro r b
  have hK1 : 0<K+1 := by linarith
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hK1.le
  have hr1 : r<1 := (div_lt_one hK1).mpr (by linarith)
  have hr2 : r^2 ≤ 1 := by nlinarith
  have hcr2 : c^2*r^2 ≤ c^2 := by nlinarith [sq_nonneg c]
  have ha : 0<1-c^2 := by nlinarith
  have hd : 0<1-c^2*r^2 := by linarith
  exact ⟨div_pos ha hd, (div_le_one hd).mpr (by linarith)⟩

omit [Nonempty k] in
/-- DRE26 (13), with both inequalities displayed. All entropy bounds are
derived from finite physical matrices; no entropy or conditional-entropy
inequality is a premise. A,B are faithful reference blocks, while C₀,C₁ may
be singular. The helper ceiling M need not be attained. -/
theorem physical_entropy_cancellation_chain
    (A B C₀ C₁ τ : Matrix k k ℂ) (hA : A.PosDef) (hB : B.PosDef)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hS : A + B = τ) (hC : C₀ + C₁ = τ) (hτTr : rTr τ = 1)
    (c K M : ℝ) (hc : 0 < c) (hc1 : c < 1) (hK : 1 ≤ K)
    (hM : 0 < M) (hhi : τ ≤ M • (1 : Matrix k k ℂ)) :
    let r := (K-1)/(K+1)
    let b := (1-c^2)/(1-c^2*r^2)
    let C := reference C₀ C₁
    let R := cqVectors c * C * (cqVectors c)ᴴ
    b*matrixEntropy C - matrixEntropy R - (1-b)*Real.log M  ≤
        b*Real.log 2 - (1-b)*(matrixEntropy τ+Real.log M) ∧
      b*Real.log 2 - (1-b)*(matrixEntropy τ+Real.log M) ≤ b*Real.log 2 := by
  intro r b C R
  have hb := source_coefficient_range c K hc hc1 hK
  change 0<b ∧ b ≤ 1 at hb
  have hbounds := physical_entropy_bounds A B C₀ C₁ τ hA hB hC₀ hC₁ hS hC hτTr c hc hc1
  have hτ : τ.PosDef := hS ▸ hA.add_posSemidef hB.posSemidef
  have hτM := helper_entropy_lower τ hτ hτTr M hM hhi
  have hcap := mul_le_mul_of_nonneg_left hbounds.2.1 hb.1.le
  have hscale := mul_nonneg (sub_nonneg.mpr hb.2) (by linarith : 0 ≤ matrixEntropy τ+Real.log M)
  constructor
  · dsimp only [C,R]
    nlinarith [hbounds.2.2]
  · nlinarith

omit [Nonempty k] in
/-- The final source (13) bound, specialized to K=M/m. It is independent of
finite helper rank and permits singular comparisons. This does not assert
the affine converse, pinching decrease, or singular-reference limit. -/
theorem physical_entropy_cancellation
    (A B C₀ C₁ τ : Matrix k k ℂ) (hA : A.PosDef) (hB : B.PosDef)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hS : A + B = τ) (hC : C₀ + C₁ = τ) (hτTr : rTr τ = 1)
    (c m M : ℝ) (hc : 0 < c) (hc1 : c < 1) (hm : 0 < m) (hmM : m ≤ M)
    (hhi : τ ≤ M • (1 : Matrix k k ℂ)) :
    let K := M/m
    let r := (K-1)/(K+1)
    let b := (1-c^2)/(1-c^2*r^2)
    let C := reference C₀ C₁
    let R := cqVectors c * C * (cqVectors c)ᴴ
    b*matrixEntropy C - matrixEntropy R - (1-b)*Real.log M ≤ b*Real.log 2 := by
  have h := physical_entropy_cancellation_chain A B C₀ C₁ τ hA hB hC₀ hC₁
    hS hC hτTr c (M/m) M hc hc1 ((one_le_div hm).mpr hmM) (hm.trans_le hmM) hhi
  exact h.1.trans h.2

end C149.DRE26EntropyCancellation
