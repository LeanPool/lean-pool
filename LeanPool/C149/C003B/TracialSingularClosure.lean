/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C003B.TracialSupported

/-!
# Singular closure for tracial binary CQ channels

Common noise preserves the tracial helper and makes the input and output states faithful.
Taking the regularization limit extends the scalar bound to supported singular pairs.
-/

@[expose] public section

noncomputable section
open Matrix Unitary Filter
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator Topology
namespace C003B.TracialAllState
open QuantumEntropy PositiveTrace TracialBinaryCQ BinaryPinchDPI SupportedRegularization
open C149.SchurGraph C149.SingularLogLeakage C149.GraphEntropyExpansion
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The common noise obtained from the half-identity effect by binary pinching. -/
def tracialNoise : Matrix (Fin 2 × n) (Fin 2 × n) ℂ :=
  pinchedState ((1/2:ℝ) • (1 : Matrix n n ℂ))

lemma tracialNoise_literal :
    tracialNoise (n:=n) = (2*(Fintype.card n : ℝ))⁻¹ • (1 : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) := by
  rw [tracialNoise,pinchedState_product]
  have hb : binaryState (1/2) = (1/2:ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [binaryState,binarySpectrum,realDiagonal,Matrix.one_apply,Complex.real_smul]
  rw [hb,Matrix.smul_kronecker,Matrix.one_kronecker_one,smul_smul]
  congr 1
  simp [_root_.mul_inv_rev,mul_comm]

omit [Fintype n] in
lemma half_faithfulEffect : FaithfulEffect ((1 / 2 : ℝ) • (1 : Matrix n n ℂ)) := by
  have hhalf : ((1 / 2 : ℝ) • (1 : Matrix n n ℂ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have hcompl : (1 : Matrix n n ℂ) - (1 / 2 : ℝ) • 1 = (1 / 2 : ℝ) • 1 := by
    nth_rw 1 [← one_smul ℝ (1 : Matrix n n ℂ)]
    rw [← sub_smul]
    norm_num
  exact ⟨hhalf, hcompl.symm ▸ hhalf⟩

lemma tracialNoise_faithfulDensity [Nonempty n] : IsFaithfulDensity (tracialNoise (n:=n)) := by
  rw [tracialNoise,← spectralState_const (1 : unitary (Matrix n n ℂ)) (1/2),pinchedState_spectral]
  exact SpectralBlockTrace.normalizedLift_faithfulDensity _ _
    (fun _ => binaryState_faithfulDensity _ (by norm_num) (by norm_num))
lemma tracialNoise_marginal : TracialMarginal (tracialNoise (n:=n)) :=
  pinchedState_helperMarginal _

omit [Fintype n] [DecidableEq n] in
lemma helperMarginal_add (R S : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) :
    helperMarginal (R + S) = helperMarginal R + helperMarginal S := by
  ext i j
  simp [helperMarginal,Finset.sum_add_distrib]
omit [Fintype n] [DecidableEq n] in
lemma helperMarginal_smul (c : ℝ) (R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) :
    helperMarginal (c • R) = c • helperMarginal R := by
  ext i j
  simp [helperMarginal]

/-- Add common noise and renormalize by the resulting total mass. -/
def tracialRegularize
    (R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) (ε : ℝ) : Matrix (Fin 2 × n) (Fin 2 × n) ℂ :=
  (1+ε)⁻¹ • (R+ε • tracialNoise)

lemma tracialRegularize_faithfulDensity [Nonempty n]
    {R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ} (hR : R.PosSemidef) (hRt : trace R = 1)
    {ε : ℝ} (hε : 0 < ε) : IsFaithfulDensity (tracialRegularize R ε) := by
  refine ⟨normalized_common_noise_posDef hR tracialNoise_faithfulDensity.1 hε,?_⟩
  have hne : 1+ε ≠ 0 := ne_of_gt (by linarith)
  simp only [tracialRegularize,trace_smul,trace_add,hRt,
    tracialNoise_faithfulDensity.2,Complex.real_smul,mul_one]
  push_cast
  field_simp

/-- The common normalized noise preserves exactly the original tracial helper. -/
lemma tracialRegularize_marginal
    {R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ} (hR : TracialMarginal R)
    {ε : ℝ} (hε : 0 < ε) : TracialMarginal (tracialRegularize R ε) := by
  change helperMarginal _ = _
  rw [tracialRegularize,helperMarginal_smul,helperMarginal_add,helperMarginal_smul,
    tracialNoise_marginal,hR,smul_smul,← add_smul,smul_smul]
  have he : (1+ε)⁻¹ * ((Fintype.card n : ℝ)⁻¹ + ε*(Fintype.card n : ℝ)⁻¹) =
      (Fintype.card n : ℝ)⁻¹ := by
    have hne : 1+ε ≠ 0 := ne_of_gt (by linarith)
    field_simp
  rw [he]

omit [Fintype m] [DecidableEq m] in
lemma binaryCQAction_tracialRegularize (τ₀ τ₁ : Matrix m m ℂ)
    (R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) (ε : ℝ) :
    binaryCQAction τ₀ τ₁ (tracialRegularize R ε) =
      (1+ε)⁻¹ • (binaryCQAction τ₀ τ₁ R + ε • binaryCQAction τ₀ τ₁ tracialNoise) := by
  simp only [tracialRegularize,binaryCQAction_smul,binaryCQAction_add]

omit [DecidableEq m] in
lemma binaryCQAction_tracialNoise_posDef [Nonempty n]
    (τ₀ τ₁ : Matrix m m ℂ) (hτ : OnCommonSupport τ₀ τ₁) :
    (binaryCQAction τ₀ τ₁ (tracialNoise (n:=n))).PosDef := by
  rw [tracialNoise,binaryCQAction_pinched]
  exact (faithful_pinched_physical τ₀ τ₁ hτ half_faithfulEffect).2.1.1

/-- Actual convergence of both sides along the SAME literal normalized noise.
The output support condition is derived from the channel structure. -/
theorem tracialRegularize_input_output_limits [Nonempty n]
    (τ₀ τ₁ : Matrix m m ℂ) (hτ : OnCommonSupport τ₀ τ₁)
    {R S : Matrix (Fin 2 × n) (Fin 2 × n) ℂ}
    (hR : R.PosSemidef) (hS : S.PosSemidef) (hs : KernelSupported R S hS)
    {ι : Type*} {l : Filter ι} (ε : ι → ℝ)
    (hεpos : ∀ᶠ i in l, 0 < ε i) (hε : Tendsto ε l (𝓝 0)) :
    Tendsto (fun i => quantumRelEntropy (tracialRegularize R (ε i)) (tracialRegularize S (ε i)))
      l (𝓝 (quantumRelEntropy R S)) ∧
    Tendsto (fun i => quantumRelEntropy
      (binaryCQAction τ₀ τ₁ (tracialRegularize R (ε i)))
      (binaryCQAction τ₀ τ₁ (tracialRegularize S (ε i))))
      l (𝓝 (quantumRelEntropy (binaryCQAction τ₀ τ₁ R) (binaryCQAction τ₀ τ₁ S))) := by
  constructor
  · exact tendsto_quantumRelEntropy_normalized_common_noise hR hS
      tracialNoise_faithfulDensity.1 hs ε hεpos hε
  · simp only [binaryCQAction_tracialRegularize]
    exact tendsto_quantumRelEntropy_normalized_common_noise
      (binaryCQAction_posSemidef hτ.1 hτ.2.1 hR)
      (binaryCQAction_posSemidef hτ.1 hτ.2.1 hS)
      (binaryCQAction_tracialNoise_posDef τ₀ τ₁ hτ)
      (binaryCQAction_kernelSupported hτ.1 hτ.2.1 hR hS hs) ε hεpos hε

/-- Finite-divergence singular closure for arbitrary coherent PSD density pairs
with exact tracial helper and zero reference-kernel leakage. -/
theorem scalar_bound_transfer_supported [Nonempty n]
    (τ₀ τ₁ : Matrix m m ℂ) (hτ : OnCommonSupport τ₀ τ₁) (η : ℝ) (hη0 : 0 ≤ η)
    (hη : ∀ p q : ℝ, 0 < p → p < 1 → 0 < q → q < 1 →
      quantumRelEntropy (omega τ₀ τ₁ p) (omega τ₀ τ₁ q) ≤ η * binaryDivergence p q)
    {R S : Matrix (Fin 2 × n) (Fin 2 × n) ℂ}
    (hR : R.PosSemidef) (hS : S.PosSemidef) (hRt : trace R = 1) (hSt : trace S = 1)
    (hRm : TracialMarginal R) (hSm : TracialMarginal S) (hs : KernelSupported R S hS) :
    quantumRelEntropy (binaryCQAction τ₀ τ₁ R) (binaryCQAction τ₀ τ₁ S) ≤
      η * quantumRelEntropy R S := by
  have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hεpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨hin,hout⟩ := tracialRegularize_input_output_limits τ₀ τ₁ hτ hR hS hs
    (fun ε : ℝ => ε) hεpos hε
  apply le_of_tendsto_of_tendsto hout (tendsto_const_nhds.mul hin)
  filter_upwards [hεpos] with ε hε
  exact scalar_bound_transfer_faithful τ₀ τ₁ hτ η hη0 hη
    (tracialRegularize_faithfulDensity hR hRt hε) (tracialRegularize_faithfulDensity hS hSt hε)
    (tracialRegularize_marginal hRm hε) (tracialRegularize_marginal hSm hε)

lemma kernelSupported_of_posDef {A B : Matrix n n ℂ} (hB : B.PosDef) :
    KernelSupported A B hB.posSemidef := by
  have hK : K hB.isHermitian = 0 := hB.isUnit.mul_left_cancel (by rw [F_mul_K,mul_zero])
  simp only [KernelSupported,hK,mul_zero,trace_zero,Complex.zero_re]

omit [DecidableEq m] in
/-- Regularized outputs are actual faithful densities on the supplied common
output support, with no ambient endpoint-faithfulness assumption. -/
lemma binaryCQAction_tracialRegularize_faithfulDensity [Nonempty n]
    (τ₀ τ₁ : Matrix m m ℂ) (hτ : OnCommonSupport τ₀ τ₁)
    {R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ} (hR : R.PosSemidef) (hRt : trace R = 1)
    (hRm : TracialMarginal R) {ε : ℝ} (hε : 0 < ε) :
    IsFaithfulDensity (binaryCQAction τ₀ τ₁ (tracialRegularize R ε)) := by
  rw [binaryCQAction_eq_cqOutput τ₀ τ₁ (tracialRegularize_marginal hRm hε)]
  exact (faithful_pinched_physical τ₀ τ₁ hτ (extractedEffect_faithful
    (tracialRegularize_faithfulDensity hR hRt hε).1 (tracialRegularize_marginal hRm hε))).2.1

/-- Equality of admissible nonnegative coefficient bounds, now on the full
finite-divergence supported tracial domain, including singular coherent pairs. -/
theorem scalar_bound_iff_supported_tracial_bound [Nonempty n]
    (τ₀ τ₁ : Matrix m m ℂ) (hτ : OnCommonSupport τ₀ τ₁) (η : ℝ) (hη0 : 0 ≤ η) :
    (∀ p q : ℝ, 0 < p → p < 1 → 0 < q → q < 1 →
      quantumRelEntropy (omega τ₀ τ₁ p) (omega τ₀ τ₁ q) ≤ η * binaryDivergence p q) ↔
    (∀ R S : Matrix (Fin 2 × n) (Fin 2 × n) ℂ,
      ∀ (_hR : R.PosSemidef) (hS : S.PosSemidef), trace R = 1 → trace S = 1 →
      TracialMarginal R → TracialMarginal S → KernelSupported R S hS →
      quantumRelEntropy (binaryCQAction τ₀ τ₁ R) (binaryCQAction τ₀ τ₁ S) ≤
        η * quantumRelEntropy R S) := by
  constructor
  · intro h R S hR hS hRt hSt hRm hSm hs
    exact scalar_bound_transfer_supported τ₀ τ₁ hτ η hη0 h hR hS hRt hSt hRm hSm hs
  · intro h
    apply (scalar_bound_iff_faithful_tracial_bound (n:=n) τ₀ τ₁ hτ η hη0).mpr
    intro R S hR hS hRm hSm
    exact h R S hR.1.posSemidef hS.1.posSemidef hR.2 hS.2 hRm hSm
      (kernelSupported_of_posDef hS.1)

/-- Equality of all ratio upper bounds on the positive-input-information
supported domain. Product states supply the literal reverse witnesses. -/
theorem scalar_ratio_bound_iff_supported_tracial_ratio_bound [Nonempty n]
    (τ₀ τ₁ : Matrix m m ℂ) (hτ : OnCommonSupport τ₀ τ₁) (η : ℝ) (hη0 : 0 ≤ η) :
    (∀ p q : ℝ, 0 < p → p < 1 → 0 < q → q < 1 → p ≠ q →
      quantumRelEntropy (omega τ₀ τ₁ p) (omega τ₀ τ₁ q) / binaryDivergence p q ≤ η) ↔
    (∀ R S : Matrix (Fin 2 × n) (Fin 2 × n) ℂ,
      ∀ (_hR : R.PosSemidef) (hS : S.PosSemidef), trace R = 1 → trace S = 1 →
      TracialMarginal R → TracialMarginal S → KernelSupported R S hS →
      0 < quantumRelEntropy R S →
      quantumRelEntropy (binaryCQAction τ₀ τ₁ R) (binaryCQAction τ₀ τ₁ S) /
        quantumRelEntropy R S ≤ η) := by
  constructor
  · intro h R S hR hS hRt hSt hRm hSm hs hD
    apply (div_le_iff₀ hD).mpr
    apply scalar_bound_transfer_supported τ₀ τ₁ hτ η hη0 _ hR hS hRt hSt hRm hSm hs
    intro p q hp hp1 hq hq1
    by_cases hpq : p = q
    · subst q
      simp [quantumRelEntropy,rTr,binaryDivergence,hp.ne',(sub_pos.mpr hp1).ne']
    · exact (div_le_iff₀ (binaryDivergence_pos p q hp hp1 hq hq1 hpq)).mp
        (h p q hp hp1 hq hq1 hpq)
  · intro h p q hp hp1 hq hq1 hpq
    obtain ⟨R,S,hR,hS,hRm,hSm,hD,he⟩ :=
      positive_product_ratio_witness (n:=n) τ₀ τ₁ hτ p q hp hp1 hq hq1 hpq
    rw [← he]
    exact h R S hR.1.posSemidef hS.1.posSemidef hR.2 hS.2 hRm hSm
      (kernelSupported_of_posDef hS.1) hD

end C003B.TracialAllState
