/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.FixedHelperFaithful
public import LeanPool.C149.C003B.TracialSingularClosure

/-! # Fixed-helper relative entropy bounds for supported inputs -/

@[expose] public section

noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Kronecker Topology Matrix.Norms.L2Operator
namespace C149.PhysicalHS
open C003B C003B.TracialBinaryCQ C003B.TracialAllState C003B.SupportedRegularization
variable {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]

/-- The literal common noise `diag(τ/2,τ/2)`, in physical label/helper coordinates. -/
def fixedHelperNoise (τ : Matrix k k ℂ) : Matrix (Fin 2 × k) (Fin 2 × k) ℂ :=
  labelReindex (reference ((1/2:ℝ) • τ) ((1/2:ℝ) • τ))

omit [DecidableEq k] [Nonempty k] in
lemma fixedHelperNoise_literal (τ : Matrix k k ℂ) :
    fixedHelperNoise τ = ((1/2:ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ τ := by
  ext ⟨b,i⟩ ⟨d,j⟩
  fin_cases b <;> fin_cases d <;>
    simp [fixedHelperNoise,labelReindex,labelCoordinates,Matrix.reindexAlgEquiv,
      Matrix.reindex,reference,Matrix.kroneckerMap_apply,Complex.real_smul]

omit [DecidableEq k] [Nonempty k] in
lemma fixedHelperNoise_blocks (τ : Matrix k k ℂ) (b : Fin 2) :
    physicalLabelBlock (fixedHelperNoise τ) b = (1/2:ℝ) • τ := by
  ext i j
  fin_cases b <;>
    simp [physicalLabelBlock,fixedHelperNoise,labelReindex,labelCoordinates,
      Matrix.reindexAlgEquiv,Matrix.reindex,reference]

omit [DecidableEq k] [Nonempty k] in
lemma fixedHelperNoise_marginal (τ : Matrix k k ℂ) :
    helperMarginal (fixedHelperNoise τ) = τ := by
  rw [← physicalLabelBlock_sum,fixedHelperNoise_blocks,fixedHelperNoise_blocks,← add_smul]
  norm_num

omit [DecidableEq k] [Nonempty k] in
lemma fixedHelperNoise_posDef {τ : Matrix k k ℂ} (hτ : τ.PosDef) :
    (fixedHelperNoise τ).PosDef :=
  (reference_posDef (hτ.smul (by norm_num : (0:ℝ)<1/2))
    (hτ.smul (by norm_num : (0:ℝ)<1/2))).submatrix labelCoordinates.symm.injective

omit [DecidableEq k] [Nonempty k] in
lemma fixedHelperNoise_trace (τ : Matrix k k ℂ) : trace (fixedHelperNoise τ) = trace τ := by
  rw [fixedHelperNoise,labelReindex_trace]
  simp only [trace, reference, one_div, diag_apply, Fintype.sum_sum_type,
    fromBlocks_apply₁₁, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_ofNat, fromBlocks_apply₂₂]
  rw [← Finset.mul_sum]
  ring

/-- Mix with the common fixed-helper noise and normalize by `1 + ε`. -/
def fixedHelperRegularize (τ : Matrix k k ℂ)
    (R : Matrix (Fin 2 × k) (Fin 2 × k) ℂ) (ε : ℝ) :
    Matrix (Fin 2 × k) (Fin 2 × k) ℂ :=
  (1+ε)⁻¹ • (R+ε • fixedHelperNoise τ)

omit [DecidableEq k] [Nonempty k] in
lemma fixedHelperRegularize_faithfulDensity {τ : Matrix k k ℂ} (hτ : τ.PosDef)
    (hτt : trace τ = 1) {R : Matrix (Fin 2 × k) (Fin 2 × k) ℂ}
    (hR : R.PosSemidef) (hRt : trace R = 1) {ε : ℝ} (hε : 0 < ε) :
    QuantumEntropy.IsFaithfulDensity (fixedHelperRegularize τ R ε) := by
  refine ⟨normalized_common_noise_posDef hR (fixedHelperNoise_posDef hτ) hε,?_⟩
  have hne : 1+ε ≠ 0 := ne_of_gt (by linarith)
  simp only [fixedHelperRegularize,trace_smul,trace_add,hRt,fixedHelperNoise_trace,hτt,
    Complex.real_smul,mul_one]
  push_cast
  field_simp

omit [DecidableEq k] [Nonempty k] in
/-- Normalization preserves exactly the separately fixed helper, including for
coherent endpoints and nonuniform `τ`. -/
lemma fixedHelperRegularize_marginal {τ : Matrix k k ℂ}
    {R : Matrix (Fin 2 × k) (Fin 2 × k) ℂ} (hRτ : helperMarginal R = τ)
    {ε : ℝ} (hε : 0 < ε) : helperMarginal (fixedHelperRegularize τ R ε) = τ := by
  rw [fixedHelperRegularize,helperMarginal_smul,helperMarginal_add,helperMarginal_smul,
    fixedHelperNoise_marginal,hRτ]
  rw [show τ+ε • τ = (1+ε) • τ by module,smul_smul]
  rw [inv_mul_cancel₀ (ne_of_gt (by linarith : 0 < 1+ε)),one_smul]

omit [DecidableEq k] [Nonempty k] in
lemma binaryCQAction_fixedHelperRegularize (τ : Matrix k k ℂ)
    (R : Matrix (Fin 2 × k) (Fin 2 × k) ℂ) (ε c : ℝ) :
    binaryCQAction physicalPureZero (physicalPureOne c) (fixedHelperRegularize τ R ε) =
      (1+ε)⁻¹ • (binaryCQAction physicalPureZero (physicalPureOne c) R +
        ε • binaryCQAction physicalPureZero (physicalPureOne c) (fixedHelperNoise τ)) := by
  simp only [fixedHelperRegularize,binaryCQAction_smul,binaryCQAction_add]

omit [DecidableEq k] [Nonempty k] in
lemma binaryCQAction_fixedHelperNoise (τ : Matrix k k ℂ) (c : ℝ) :
    binaryCQAction physicalPureZero (physicalPureOne c) (fixedHelperNoise τ) =
      ((1/2:ℝ) • (physicalPureZero + physicalPureOne c)) ⊗ₖ τ := by
  ext ⟨b,i⟩ ⟨d,j⟩
  fin_cases b <;> fin_cases d <;>
    simp [fixedHelperNoise,labelReindex,labelCoordinates,Matrix.reindexAlgEquiv,
      Matrix.reindex,reference,binaryCQAction,Matrix.kroneckerMap_apply,Complex.real_smul]
      <;> ring

omit [Fintype k] [DecidableEq k] [Nonempty k] in
lemma physicalCQ_posDef [Finite k] {R : Matrix (Fin 2 × k) (Fin 2 × k) ℂ}
    (hR : R.PosDef) {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) :
    (binaryCQAction physicalPureZero (physicalPureOne c) R).PosDef := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  rw [← physicalCQ_coordinates R hc hc1]
  exact (cqOutput_posDef (reference_posDef (physicalLabelBlock_posDef hR 0)
    (physicalLabelBlock_posDef hR 1)) hc hc1).submatrix labelCoordinates.symm.injective

omit [DecidableEq k] [Nonempty k] in
lemma physicalCQ_trace (R : Matrix (Fin 2 × k) (Fin 2 × k) ℂ) (c : ℝ) :
    trace (binaryCQAction physicalPureZero (physicalPureOne c) R) = trace R := by
  simp only [trace, physicalPureZero, physicalPureOne, Complex.ofReal_pow, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one, diag_apply, binaryCQAction, Fin.isValue, of_apply,
    cons_val', cons_val_fin_one, Fintype.sum_prod_type, Fin.sum_univ_two, cons_val_zero, mul_one,
    cons_val_one, mul_zero, zero_add]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

omit [DecidableEq k] [Nonempty k] in
/-- Actual output faithfulness and trace normalization along the same noise path. -/
lemma fixedHelperRegularize_output_faithfulDensity {τ : Matrix k k ℂ}
    (hτ : τ.PosDef) (hτt : trace τ = 1)
    {R : Matrix (Fin 2 × k) (Fin 2 × k) ℂ} (hR : R.PosSemidef) (hRt : trace R = 1)
    {ε c : ℝ} (hε : 0 < ε) (hc : 0 ≤ c) (hc1 : c < 1) :
    QuantumEntropy.IsFaithfulDensity
      (binaryCQAction physicalPureZero (physicalPureOne c) (fixedHelperRegularize τ R ε)) := by
  have h := fixedHelperRegularize_faithfulDensity hτ hτt hR hRt hε
  exact ⟨physicalCQ_posDef h.1 hc hc1,(physicalCQ_trace _ c).trans h.2⟩

omit [Nonempty k] in
/-- Both genuine oriented Umegaki limits, with output support transported by the
proved positive literal CQ map. No output-support or regularization premise is added. -/
theorem fixedHelperRegularize_input_output_limits {τ : Matrix k k ℂ} (hτ : τ.PosDef)
    {R S : Matrix (Fin 2 × k) (Fin 2 × k) ℂ}
    (hR : R.PosSemidef) (hS : S.PosSemidef) (hs : KernelSupported R S hS)
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {ι : Type*} {l : Filter ι} (ε : ι → ℝ)
    (hεpos : ∀ᶠ i in l, 0 < ε i) (hε : Tendsto ε l (𝓝 0)) :
    Tendsto (fun i => QuantumEntropy.quantumRelEntropy
      (fixedHelperRegularize τ R (ε i)) (fixedHelperRegularize τ S (ε i)))
      l (𝓝 (QuantumEntropy.quantumRelEntropy R S)) ∧
    Tendsto (fun i => QuantumEntropy.quantumRelEntropy
      (binaryCQAction physicalPureZero (physicalPureOne c) (fixedHelperRegularize τ R (ε i)))
      (binaryCQAction physicalPureZero (physicalPureOne c) (fixedHelperRegularize τ S (ε i))))
      l (𝓝 (QuantumEntropy.quantumRelEntropy
        (binaryCQAction physicalPureZero (physicalPureOne c) R)
        (binaryCQAction physicalPureZero (physicalPureOne c) S))) := by
  have hp := PureBinaryCQ.pure_onCommonSupport c hc hc1
  change OnCommonSupport physicalPureZero (physicalPureOne c) at hp
  constructor
  · exact tendsto_quantumRelEntropy_normalized_common_noise hR hS
      (fixedHelperNoise_posDef hτ) hs ε hεpos hε
  · simp only [binaryCQAction_fixedHelperRegularize]
    exact tendsto_quantumRelEntropy_normalized_common_noise
      (binaryCQAction_posSemidef hp.1 hp.2.1 hR)
      (binaryCQAction_posSemidef hp.1 hp.2.1 hS)
      (physicalCQ_posDef (fixedHelperNoise_posDef hτ) hc.le hc1)
      (binaryCQAction_kernelSupported hp.1 hp.2.1 hR hS hs) ε hεpos hε

/-- DRE23 equation (2) on the full finite-divergence supported PSD density domain
at a separately fixed faithful helper. Arbitrary label coherence is allowed. -/
theorem fixedHelper_supported_explicit_rate {τ : Matrix k k ℂ}
    {R S : Matrix (Fin 2 × k) (Fin 2 × k) ℂ}
    (hτ : τ.PosDef) (hτt : trace τ = 1)
    (hR : R.PosSemidef) (hS : S.PosSemidef) (hRt : trace R = 1) (hSt : trace S = 1)
    (hRτ : helperMarginal R = τ) (hSτ : helperMarginal S = τ)
    (hs : KernelSupported R S hS)
    {m M c : ℝ} (hm : 0 < m) (hM : 0 < M) (hc : 0 < c) (hc1 : c < 1)
    (hlo : m • (1 : Matrix k k ℂ) ≤ τ) (hhi : τ ≤ M • (1 : Matrix k k ℂ)) :
    QuantumEntropy.quantumRelEntropy
      (binaryCQAction physicalPureZero (physicalPureOne c) R)
      (binaryCQAction physicalPureZero (physicalPureOne c) S) ≤
      (1-c^2/(2*(4*(M/m)^2-1+c^2))) * QuantumEntropy.quantumRelEntropy R S ∧
      1-c^2/(2*(4*(M/m)^2-1+c^2)) < 1 := by
  have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hεpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨hin,hout⟩ := fixedHelperRegularize_input_output_limits hτ hR hS hs hc hc1
    (fun ε : ℝ => ε) hεpos hε
  have hfaith (ε : ℝ) (he : 0 < ε) := fixedHelper_faithful_explicit_rate hτ
    (fixedHelperRegularize_faithfulDensity hτ hτt hR hRt he).1
    (fixedHelperRegularize_faithfulDensity hτ hτt hS hSt he).1
    (fixedHelperRegularize_marginal hRτ he) (fixedHelperRegularize_marginal hSτ he)
    hm hM hc hc1 hlo hhi
  refine ⟨?_,(hfaith 1 (by norm_num)).2⟩
  apply le_of_tendsto_of_tendsto hout (tendsto_const_nhds.mul hin)
  filter_upwards [hεpos] with ε he
  exact (hfaith ε he).1

end C149.PhysicalHS
