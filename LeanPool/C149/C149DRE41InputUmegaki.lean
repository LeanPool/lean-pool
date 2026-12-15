/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE41InputLog
public import LeanPool.C149.C149.GraphEntropyExpansion
public import LeanPool.C149.C149.ProfileRelativeEntropy

/-!
# DRE41 actual input Umegaki coefficient

The proof of native DRE41 section 2.4's input join uses the exact faithful
comparison regularization. Arbitrary finite complex frames, unused directions,
singular fixed comparisons and uncapped positive raw rates are retained.
The log/sandwich interface uses general S*S=tau. The finite-time construction's
diagonal-helper specialization is not by itself an arbitrary-basis witness.
Exact-input calibration and the noisy output coefficient are separate.
-/

@[expose] public section



noncomputable section
open Matrix Unitary Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE41.InputUmegaki
open C149.DRE41.PhysicalWitness C149.DRE41.InputLog
open C003B.QuantumEntropy C003B.PositiveTrace

variable {H J₀ J₁ : Type*}
variable [Fintype H] [DecidableEq H]
variable [Fintype J₀] [DecidableEq J₀]
variable [Fintype J₁] [DecidableEq J₁]

/-- The literal source comparison regularization parameter T^-2. -/
def comparisonNoise (s : ℝ) : ℝ := (s^2)⁻¹

/-- The binary comparison, preserving both physical blocks explicitly. -/
def comparisonState (τ C₀ : Matrix H H ℂ) (s : ℝ) :
    Matrix (H ⊕ H) (H ⊕ H) ℂ :=
  blockState (regularizedBlock τ C₀ (comparisonNoise s))
    (regularizedBlock τ (τ-C₀) (comparisonNoise s))

/-- The source reference's literal first physical block. -/
def physicalBlock (S : Matrix H H ℂ)
    (U₀ : Matrix H J₀ ℂ) (U₁ : Matrix H J₁ ℂ)
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) (s : ℝ) : Matrix H H ℂ :=
  S * referenceEffect (S*U₀) (S*U₁)
    (fun j => Real.exp (-s*γ₀ j)) (fun j => Real.exp (-s*γ₁ j)) * S

/-- The full two-label input reference with exact helper marginal. -/
def physicalState (S τ : Matrix H H ℂ)
    (U₀ : Matrix H J₀ ℂ) (U₁ : Matrix H J₁ ℂ)
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) (s : ℝ) :
    Matrix (H ⊕ H) (H ⊕ H) ℂ :=
  let A₀ := physicalBlock S U₀ U₁ γ₀ γ₁ s
  blockState A₀ (τ-A₀)

theorem comparisonNoise_tendsto : Tendsto comparisonNoise atTop (𝓝 0) := by
  change Tendsto (fun s : ℝ => (s^2)⁻¹) atTop (𝓝 0)
  simpa only [inv_pow, zero_pow (by decide : 2 ≠ 0)] using
    (tendsto_inv_atTop_zero.pow 2 : Tendsto (fun s : ℝ => s⁻¹ ^ 2) atTop (𝓝 ((0:ℝ)^2)))

theorem comparisonNoise_eventually :
    ∀ᶠ s : ℝ in atTop, 0 < comparisonNoise s ∧ comparisonNoise s < 1 := by
  filter_upwards [eventually_gt_atTop (1:ℝ)] with s hs
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have hs2 : 1 < s^2 := by nlinarith
  exact ⟨inv_pos.mpr (sq_pos_of_pos hs0), inv_lt_one_of_one_lt₀ hs2⟩

omit [Fintype H] [DecidableEq H] in
theorem regularizedBlock_complement (τ C : Matrix H H ℂ) (η : ℝ) :
    τ-regularizedBlock τ C η = regularizedBlock τ (τ-C) η := by
  unfold regularizedBlock
  module

omit [Fintype H] [DecidableEq H] in
theorem comparisonState_marginal (τ C : Matrix H H ℂ) (s : ℝ) :
    helperMarginal (comparisonState τ C s) = τ := by
  rw [comparisonState, helperMarginal_blockState]
  unfold regularizedBlock
  module

omit [DecidableEq H] in
theorem comparisonState_faithful_eventually {τ C₀ : Matrix H H ℂ}
    (hτ : τ.PosDef) (htrace : τ.trace = 1)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₀ ≤ τ) :
    ∀ᶠ s : ℝ in atTop, FaithfulWithMarginal (comparisonState τ C₀ s) τ := by
  filter_upwards [comparisonNoise_eventually] with s hs
  exact (faithfulComparisonRegularization hτ htrace hC₀.nonneg hC₁ hs.1 hs.2).2.2.2

private def blockUnitary (U V : unitary (Matrix H H ℂ)) :
    unitary (Matrix (H ⊕ H) (H ⊕ H) ℂ) :=
  ⟨fromBlocks (U : Matrix H H ℂ) 0 0 (V : Matrix H H ℂ), by
    rw [Unitary.mem_iff]
    constructor
    · change (fromBlocks (U : Matrix H H ℂ) 0 0 (V : Matrix H H ℂ))ᴴ *
        fromBlocks (U : Matrix H H ℂ) 0 0 (V : Matrix H H ℂ) = 1
      rw [fromBlocks_conjTranspose, fromBlocks_multiply]
      have hU : (U : Matrix H H ℂ)ᴴ * U = 1 := coe_star_mul_self U
      have hV : (V : Matrix H H ℂ)ᴴ * V = 1 := coe_star_mul_self V
      simpa only [conjTranspose_zero, mul_zero, zero_mul, add_zero, zero_add,
        hU, hV] using (fromBlocks_one (l := H) (m := H) (α := ℂ))
    · change fromBlocks (U : Matrix H H ℂ) 0 0 (V : Matrix H H ℂ) *
        (fromBlocks (U : Matrix H H ℂ) 0 0 (V : Matrix H H ℂ))ᴴ = 1
      rw [fromBlocks_conjTranspose, fromBlocks_multiply]
      have hU : (U : Matrix H H ℂ) * Uᴴ = 1 := coe_mul_star_self U
      have hV : (V : Matrix H H ℂ) * Vᴴ = 1 := coe_mul_star_self V
      simpa only [conjTranspose_zero, mul_zero, zero_mul, add_zero, zero_add,
        hU, hV] using (fromBlocks_one (l := H) (m := H) (α := ℂ))⟩

private theorem block_spectral
    {A B : Matrix H H ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    blockState A B =
      conjStarAlgAut ℂ _ (blockUnitary hA.eigenvectorUnitary hB.eigenvectorUnitary)
        (realDiagonal (Sum.elim hA.eigenvalues hB.eigenvalues)) := by
  have hAs : A = (hA.eigenvectorUnitary : Matrix H H ℂ) *
      realDiagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix H H ℂ)ᴴ := by
    simpa [realDiagonal, Function.comp_def, star_eq_conjTranspose,
      Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hBs : B = (hB.eigenvectorUnitary : Matrix H H ℂ) *
      realDiagonal hB.eigenvalues *
      (hB.eigenvectorUnitary : Matrix H H ℂ)ᴴ := by
    simpa [realDiagonal, Function.comp_def, star_eq_conjTranspose,
      Unitary.conjStarAlgAut_apply] using hB.spectral_theorem
  rw [conjStarAlgAut_apply]
  change fromBlocks A 0 0 B =
    fromBlocks (hA.eigenvectorUnitary : Matrix H H ℂ) 0 0
      (hB.eigenvectorUnitary : Matrix H H ℂ) *
    realDiagonal (Sum.elim hA.eigenvalues hB.eigenvalues) *
    (fromBlocks (hA.eigenvectorUnitary : Matrix H H ℂ) 0 0
      (hB.eigenvectorUnitary : Matrix H H ℂ))ᴴ
  rw [show realDiagonal (Sum.elim hA.eigenvalues hB.eigenvalues) =
      fromBlocks (realDiagonal hA.eigenvalues) 0 0
        (realDiagonal hB.eigenvalues) by
        ext i j
        cases i <;> cases j <;> simp [realDiagonal, Matrix.fromBlocks, Matrix.diagonal]]
  simp only [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
    mul_zero, zero_mul, add_zero, zero_add]
  rw [← hAs, ← hBs]

theorem cfc_blockState
    (f : ℝ → ℝ) {A B : Matrix H H ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    cfc f (blockState A B) =
      blockState (cfc f A) (cfc f B) := by
  rw [block_spectral hA hB,
    cfc_unitary_conjugate f _ (realDiagonal_isHermitian _), cfc_realDiagonal]
  rw [hA.cfc_eq f, hB.cfc_eq f]
  unfold blockState Matrix.IsHermitian.cfc
  rw [conjStarAlgAut_apply, conjStarAlgAut_apply, conjStarAlgAut_apply]
  change fromBlocks (hA.eigenvectorUnitary : Matrix H H ℂ) 0 0
      (hB.eigenvectorUnitary : Matrix H H ℂ) *
    realDiagonal (f ∘ Sum.elim hA.eigenvalues hB.eigenvalues) *
    (fromBlocks (hA.eigenvectorUnitary : Matrix H H ℂ) 0 0
      (hB.eigenvectorUnitary : Matrix H H ℂ))ᴴ =
    fromBlocks ((hA.eigenvectorUnitary : Matrix H H ℂ) *
      realDiagonal (f ∘ hA.eigenvalues) *
      (hA.eigenvectorUnitary : Matrix H H ℂ)ᴴ) 0 0
      ((hB.eigenvectorUnitary : Matrix H H ℂ) *
      realDiagonal (f ∘ hB.eigenvalues) *
      (hB.eigenvectorUnitary : Matrix H H ℂ)ᴴ)
  rw [show realDiagonal (f ∘ Sum.elim hA.eigenvalues hB.eigenvalues) =
      fromBlocks (realDiagonal (f ∘ hA.eigenvalues)) 0 0
        (realDiagonal (f ∘ hB.eigenvalues)) by
        ext i j
        cases i <;> cases j <;> simp [realDiagonal, Matrix.fromBlocks, Matrix.diagonal]]
  simp only [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
    mul_zero, zero_mul, add_zero, zero_add]

/-- Exact blockwise cross entropy, without commuting reference/comparison. -/
theorem block_crossEntropy {A₀ A₁ : Matrix H H ℂ}
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian)
    (C₀ C₁ : Matrix H H ℂ) :
    -(trace (blockState C₀ C₁ * CFC.log (blockState A₀ A₁))).re =
      -(trace (C₀*CFC.log A₀)).re - (trace (C₁*CFC.log A₁)).re := by
  change -(trace (blockState C₀ C₁ * cfc Real.log (blockState A₀ A₁))).re = _
  rw [cfc_blockState Real.log hA₀ hA₁]
  simp only [blockState, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add]
  change -(trace (blockState (C₀*cfc Real.log A₀) (C₁*cfc Real.log A₁))).re = _
  rw [trace_blockState, Complex.add_re]
  simp only [CFC.log]
  ring

/-- Affine comparison regularization is exact at every finite scale. -/
theorem inputCrossEntropy_regularized (S τ C₀ : Matrix H H ℂ)
    (U₀ : Matrix H J₀ ℂ) (U₁ : Matrix H J₁ ℂ)
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) (s η : ℝ) :
    inputCrossEntropy S τ (regularizedBlock τ C₀ η) U₀ U₁ γ₀ γ₁ s =
      (1-η) * inputCrossEntropy S τ C₀ U₀ U₁ γ₀ γ₁ s +
      η * inputCrossEntropy S τ ((1/2:ℝ) • τ) U₀ U₁ γ₀ γ₁ s := by
  unfold inputCrossEntropy
  rw [regularizedBlock_complement]
  have hhalf : τ - (1/2:ℝ) • τ = (1/2:ℝ) • τ := by module
  rw [hhalf]
  simp only [regularizedBlock, Matrix.add_mul, Matrix.smul_mul, trace_add,
    trace_smul, Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

omit [Fintype H] [DecidableEq H] in
private theorem regularizedBlock_tendsto (τ C : Matrix H H ℂ) :
    Tendsto (fun s => regularizedBlock τ C (comparisonNoise s)) atTop (𝓝 C) := by
  have h₁ := ((tendsto_const_nhds (x:=(1:ℝ))).sub comparisonNoise_tendsto).smul
    (tendsto_const_nhds (x:=C))
  have h₂ := (comparisonNoise_tendsto.div_const 2).smul
    (tendsto_const_nhds (x:=τ))
  simpa [regularizedBlock] using h₁.add h₂

omit [Fintype H] [DecidableEq H] in
private theorem regularizedBlock_isHermitian {τ C : Matrix H H ℂ}
    (hτ : τ.IsHermitian) (hC : C.IsHermitian) (η : ℝ) :
    (regularizedBlock τ C η).IsHermitian :=
  (hC.smul (IsSelfAdjoint.all _)).add (hτ.smul (IsSelfAdjoint.all _))

/-- Actual self entropy converges even when the original comparison is singular. -/
theorem comparison_selfEntropy_tendsto {τ C₀ : Matrix H H ℂ}
    (hτ : τ.IsHermitian) (hC₀ : C₀.IsHermitian) :
    Tendsto (fun s => (trace (comparisonState τ C₀ s *
      CFC.log (comparisonState τ C₀ s))).re) atTop
      (𝓝 (trace (blockState C₀ (τ-C₀) * CFC.log (blockState C₀ (τ-C₀)))).re) := by
  have hconv : Tendsto (comparisonState τ C₀) atTop (𝓝 (blockState C₀ (τ-C₀))) := by
    have hc : Continuous (fun p : Matrix H H ℂ × Matrix H H ℂ =>
        blockState p.1 p.2) := by
      exact continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd
    exact hc.continuousAt.tendsto.comp
      ((regularizedBlock_tendsto τ C₀).prodMk_nhds (regularizedBlock_tendsto τ (τ-C₀)))
  have hherm (s : ℝ) : (comparisonState τ C₀ s).IsHermitian := by
    exact (regularizedBlock_isHermitian hτ hC₀ _).fromBlocks (by simp)
      (regularizedBlock_isHermitian hτ (hτ.sub hC₀) _)
  exact C149.GraphEntropyExpansion.tendsto_entropy_trace hconv hherm
    (hC₀.fromBlocks (by simp) (hτ.sub hC₀))

/-- A fixed eventual bound for the comparison's literal self-entropy trace. -/
theorem comparison_selfEntropy_bounded {τ C₀ : Matrix H H ℂ}
    (hτ : τ.IsHermitian) (hC₀ : C₀.IsHermitian) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ s : ℝ in atTop,
      |(trace (comparisonState τ C₀ s * CFC.log (comparisonState τ C₀ s))).re| ≤ K := by
  let b := (trace (blockState C₀ (τ-C₀) * CFC.log (blockState C₀ (τ-C₀)))).re
  refine ⟨|b|+1, by positivity, ?_⟩
  have hb := (comparison_selfEntropy_tendsto hτ hC₀).abs.eventually
    (gt_mem_nhds (lt_add_one |b|))
  exact hb.mono (fun _ h => h.le)

/-- The bounded comparison self entropy contributes zero at normalized scale. -/
theorem comparison_selfEntropy_normalized {τ C₀ : Matrix H H ℂ}
    (hτ : τ.IsHermitian) (hC₀ : C₀.IsHermitian) :
    Tendsto (fun s => (trace (comparisonState τ C₀ s *
      CFC.log (comparisonState τ C₀ s))).re / s) atTop (𝓝 0) :=
  (comparison_selfEntropy_tendsto hτ hC₀).div_atTop tendsto_id

/-- The source's fixed-marginal entropy cap applies to every sufficiently large
faithful comparison regularizer. This is an actual CFC entropy bound. -/
theorem comparison_entropy_cap_eventually {τ C₀ : Matrix H H ℂ}
    (hτ : τ.PosDef) (htrace : τ.trace = 1)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₀ ≤ τ) :
    ∀ᶠ s : ℝ in atTop,
      0 ≤ C149.ProfileRelativeEntropy.matrixEntropy (comparisonState τ C₀ s) ∧
      C149.ProfileRelativeEntropy.matrixEntropy (comparisonState τ C₀ s) ≤
        C149.ProfileRelativeEntropy.matrixEntropy τ + Real.log 2 := by
  filter_upwards [comparisonNoise_eventually] with s hs
  have hr := faithfulComparisonRegularization hτ htrace hC₀.nonneg hC₁ hs.1 hs.2
  have ht : rTr (comparisonState τ C₀ s) = 1 := by
    simpa only [rTr, comparisonState, Complex.one_re] using congrArg Complex.re hr.2.2.2.2.1
  exact ⟨C149.ProfileRelativeEntropy.matrixEntropy_nonneg hr.2.2.2.1 ht,
    C149.ProfileRelativeEntropy.commonMarginal_entropy_bound τ _ _ hτ
      hr.1 hr.2.1 hr.2.2.1 ht⟩

/-- Moving faithful comparison preserves the physical raw input coefficient. -/
theorem physicalInput_regularized_normalized {S τ C₀ : Matrix H H ℂ}
    {U₀ : Matrix H J₀ ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ)
    (hγ₀ : ∀ j, 0 < γ₀ j) (hγ₁ : ∀ j, 0 < γ₁ j) {m M : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hS : S.IsHermitian) (hSS : S * S = τ)
    (hτ : τ.PosDef) (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ) (hceil : τ ≤ M • (1 : Matrix H H ℂ))
    (hC₀ : C₀.PosSemidef) (hC₁ : C₀ ≤ τ) :
    Tendsto (fun s => inputCrossEntropy S τ
      (regularizedBlock τ C₀ (comparisonNoise s)) U₀ U₁ γ₀ γ₁ s / s) atTop
      (𝓝 (inputCoefficient C₀ U₀ γ₀ + inputCoefficient (τ-C₀) U₁ γ₁)) := by
  have hcentral : ((1/2:ℝ) • τ).PosSemidef := hτ.posSemidef.smul (by norm_num)
  have hcentral_le : (1/2:ℝ) • τ ≤ τ := by
    change (τ-(1/2:ℝ) • τ).PosSemidef
    convert hcentral using 1
    module
  have hfixed := physicalInput_normalized γ₀ γ₁ hγ₀ hγ₁ hm hM hS hSS hτ
    hU₀ hU₁ hcompat hfloor hceil hC₀ hC₁
  have hcenter := physicalInput_normalized γ₀ γ₁ hγ₀ hγ₁ hm hM hS hSS hτ
    hU₀ hU₁ hcompat hfloor hceil hcentral hcentral_le
  have hlim := (((tendsto_const_nhds (x:=(1:ℝ))).sub comparisonNoise_tendsto).mul
    hfixed).add (comparisonNoise_tendsto.mul hcenter)
  simp only [sub_zero, one_mul, zero_mul, add_zero] at hlim
  apply hlim.congr' (Eventually.of_forall _)
  intro s
  rw [inputCrossEntropy_regularized]
  ring

private theorem physical_blocks_eventually {S τ : Matrix H H ℂ}
    {U₀ : Matrix H J₀ ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ)
    (hγ₀ : ∀ j, 0 < γ₀ j) (hγ₁ : ∀ j, 0 < γ₁ j) {m M : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hS : S.IsHermitian) (hSS : S * S = τ)
    (hτ : τ.PosDef) (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ) (hceil : τ ≤ M • (1 : Matrix H H ℂ)) :
    ∀ᶠ s : ℝ in atTop, (physicalBlock S U₀ U₁ γ₀ γ₁ s).PosDef ∧
      (τ-physicalBlock S U₀ U₁ γ₀ γ₁ s).PosDef := by
  have hcompat' : U₁ᴴ*τ*U₀ = 0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hτ.isHermitian.eq, Matrix.conjTranspose_zero, Matrix.mul_assoc] using
      congrArg Matrix.conjTranspose hcompat
  filter_upwards [eventually_exponential_small γ₀ hγ₀
    (by positivity : 0 < min 1 (m/2)), eventually_exponential_small γ₁ hγ₁
    (by positivity : 0 < min 1 (m/2))] with s hs₀ hs₁
  refine ⟨(physicalReference_log_bounds γ₀ γ₁ s hm hM hS hSS hτ hU₀ hU₁
    hcompat hfloor hceil (fun j => (hs₀ j).trans (min_le_left _ _))
      (fun j => (hs₁ j).trans (min_le_right _ _))).1, ?_⟩
  unfold physicalBlock
  rw [physicalReference_swap hS hSS hτ hU₀ hU₁]
  exact (physicalReference_log_bounds γ₁ γ₀ s hm hM hS hSS hτ hU₁ hU₀
    hcompat' hfloor hceil (fun j => (hs₁ j).trans (min_le_left _ _))
      (fun j => (hs₀ j).trans (min_le_right _ _))).1

/-- Both literal input states are eventually faithful normalized densities with
the exact same helper marginal. -/
theorem physicalInput_faithful_eventually {S τ C₀ : Matrix H H ℂ}
    {U₀ : Matrix H J₀ ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ)
    (hγ₀ : ∀ j, 0 < γ₀ j) (hγ₁ : ∀ j, 0 < γ₁ j) {m M : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hS : S.IsHermitian) (hSS : S * S = τ)
    (hτ : τ.PosDef) (htrace : τ.trace = 1)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ) (hceil : τ ≤ M • (1 : Matrix H H ℂ))
    (hC₀ : C₀.PosSemidef) (hC₁ : C₀ ≤ τ) :
    ∀ᶠ s : ℝ in atTop,
      FaithfulWithMarginal (comparisonState τ C₀ s) τ ∧
      FaithfulWithMarginal (physicalState S τ U₀ U₁ γ₀ γ₁ s) τ := by
  filter_upwards [comparisonState_faithful_eventually hτ htrace hC₀ hC₁,
    physical_blocks_eventually γ₀ γ₁ hγ₀ hγ₁ hm hM hS hSS hτ hU₀ hU₁
      hcompat hfloor hceil] with s hc ha
  refine ⟨hc, ?_, ?_, ?_⟩
  · exact C149.PhysicalHS.reference_posDef ha.1 ha.2
  · rw [physicalState, trace_blockState, ← trace_add]
    simpa using htrace
  · rw [physicalState, helperMarginal_blockState]
    abel

/-- Full actual Umegaki input divergence along the source's faithful comparison
regularization has the prescribed raw-rate coefficient. No comparison
commutation, preparation restriction or noise cap on the positive rates occurs.
The statement is valid over every finite helper/frame type, including empty
frame families; no ambient occupancy is required. -/
theorem physicalInput_Umegaki_normalized {S τ C₀ : Matrix H H ℂ}
    {U₀ : Matrix H J₀ ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ)
    (hγ₀ : ∀ j, 0 < γ₀ j) (hγ₁ : ∀ j, 0 < γ₁ j) {m M : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hS : S.IsHermitian) (hSS : S * S = τ)
    (hτ : τ.PosDef) (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ) (hceil : τ ≤ M • (1 : Matrix H H ℂ))
    (hC₀ : C₀.PosSemidef) (hC₁ : C₀ ≤ τ) :
    Tendsto (fun s => quantumRelEntropy (comparisonState τ C₀ s)
      (physicalState S τ U₀ U₁ γ₀ γ₁ s) / s) atTop
      (𝓝 (inputCoefficient C₀ U₀ γ₀ + inputCoefficient (τ-C₀) U₁ γ₁)) := by
  have hself := comparison_selfEntropy_normalized hτ.isHermitian hC₀.isHermitian
  have hcross := physicalInput_regularized_normalized γ₀ γ₁ hγ₀ hγ₁ hm hM hS hSS
    hτ hU₀ hU₁ hcompat hfloor hceil hC₀ hC₁
  have hsum := hself.add hcross
  simp only [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [physical_blocks_eventually γ₀ γ₁ hγ₀ hγ₁ hm hM hS hSS hτ
    hU₀ hU₁ hcompat hfloor hceil] with s hs
  have he : -(trace (comparisonState τ C₀ s *
    CFC.log (physicalState S τ U₀ U₁ γ₀ γ₁ s))).re =
    inputCrossEntropy S τ (regularizedBlock τ C₀ (comparisonNoise s))
      U₀ U₁ γ₀ γ₁ s := by
    unfold inputCrossEntropy
    rw [regularizedBlock_complement]
    have hh := block_crossEntropy hs.1.isHermitian hs.2.isHermitian
      (regularizedBlock τ C₀ (comparisonNoise s))
      (regularizedBlock τ (τ-C₀) (comparisonNoise s))
    change -(trace (comparisonState τ C₀ s *
      CFC.log (physicalState S τ U₀ U₁ γ₀ γ₁ s))).re = _ at hh
    exact hh.trans (by rfl)
  change _ = (trace (comparisonState τ C₀ s *
    (CFC.log (comparisonState τ C₀ s) -
      CFC.log (physicalState S τ U₀ U₁ γ₀ γ₁ s)))).re / s
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, ← he]
  ring

/-- Native input realization for an arbitrary-basis faithful helper, with its
actual positive CFC square root and derived spectral bounds. Both states are
eventually faithful density matrices with exact marginal tau; the full actual
input divergence has the literal finite raw-rate coefficient.

This supplies the INPUT part of DRE41 section 2.4. The physical noisy OUTPUT,
uniform rate scaling, exact-input IVT calibration and Theorem 41.2 are separate.
-/
theorem source_physicalInput_Umegaki {τ C₀ : Matrix H H ℂ}
    {U₀ : Matrix H J₀ ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ)
    (hγ₀ : ∀ j, 0 < γ₀ j) (hγ₁ : ∀ j, 0 < γ₁ j)
    (hτ : τ.PosDef) (htrace : τ.trace = 1)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₀ ≤ τ) :
    (∀ᶠ s : ℝ in atTop,
      FaithfulWithMarginal (comparisonState τ C₀ s) τ ∧
      FaithfulWithMarginal (physicalState (CFC.sqrt τ) τ U₀ U₁ γ₀ γ₁ s) τ) ∧
    Tendsto (fun s => quantumRelEntropy (comparisonState τ C₀ s)
      (physicalState (CFC.sqrt τ) τ U₀ U₁ γ₀ γ₁ s) / s) atTop
      (𝓝 ((∑ j, γ₀ j * ((U₀ᴴ*C₀*U₀) j j).re) +
        ∑ j, γ₁ j * ((U₁ᴴ*(τ-C₀)*U₁) j j).re)) := by
  obtain ⟨m,M,hm,hmM,hfloor,hceil⟩ :=
    C149.GraphEntropyExpansion.faithful_noise_bounds hτ
  have hM : 0 ≤ M := hm.le.trans hmM
  have hS : (CFC.sqrt τ).IsHermitian := (CFC.sqrt_nonneg τ).posSemidef.isHermitian
  have hSS : CFC.sqrt τ * CFC.sqrt τ = τ := by
    simpa only [pow_two] using CFC.sq_sqrt τ hτ.posSemidef.nonneg
  refine ⟨physicalInput_faithful_eventually γ₀ γ₁ hγ₀ hγ₁ hm hM hS hSS
    hτ htrace hU₀ hU₁ hcompat hfloor hceil hC₀ hC₁, ?_⟩
  simpa only [inputCoefficient_eq_sum] using
    physicalInput_Umegaki_normalized γ₀ γ₁ hγ₀ hγ₁ hm hM hS hSS hτ hU₀ hU₁
      hcompat hfloor hceil hC₀ hC₁

end C149.DRE41.InputUmegaki
