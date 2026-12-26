/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149ClippedInputCost
public import LeanPool.C149.C149.DRE26CoherentAffine
public import LeanPool.C149.C149.FixedHelperSingular
public import LeanPool.C149.C149DRE41InputUmegaki

/-! A finite-time physical input-cost lower bridge for arbitrary moving faithful
reference states and possibly singular comparison states. The crossed capped
generators are not presumed to be logarithms of the raw reference. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.PhysicalInputJoin
open C003B C003B.QuantumEntropy C003B.PositiveTrace C003B.TracialBinaryCQ
open C149.PhysicalHS C149.ProfileRelativeEntropy C149.ProfileIntegral
open C149.ClippedReference C149.ClippedInputCost
open C149.DRE41.InputUmegaki C149.DRE41.PhysicalWitness
open C149.DRE26EntropyCancellation C149.DRE26CoherentAffine

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

omit [Nonempty H] in
private lemma raw_cross_ge_clipped {A C : Matrix H H ℂ}
    (hA : A.PosDef) (hC : C.PosSemidef) {b T : ℝ} (hT : 0 < T) :
    T * cappedInputCoefficient A C b T ≤
      -(Matrix.trace (C * CFC.log A)).re + Real.log 2 * (Matrix.trace C).re := by
  have horder := clippedBlock_order_comparison hA.posSemidef b T
  have hAP : A ≤ additiveFloor A b T := by
    exact horder.1.trans horder.2.1
  have hlog := CFC.log_le_log hAP hA.isStrictlyPositive
  have htr := C003B.PositiveTrace.trace_mul_nonneg hC (Matrix.le_iff.mp hlog)
  have hraw : inputCross A C b T ≤ -(Matrix.trace (C * CFC.log A)).re := by
    unfold inputCross
    have hh : (Matrix.trace (C*CFC.log A)).re ≤
        (Matrix.trace (C*CFC.log (additiveFloor A b T))).re := by
      simpa only [C003B.PositiveTrace.rTr, Matrix.mul_sub, Matrix.trace_sub,
        Complex.sub_re, sub_nonneg] using htr
    linarith
  have hclip := (clipped_additive_cross_bound hA.posSemidef hC (b := b) hT).2
  linarith

omit [Nonempty H] in
/-- For any finite physical binary blocks with a faithful raw reference,
capped generator cost is controlled by actual pinched Umegaki input cost.
The entropy constant is uniform over moving comparison states. -/
theorem faithful_pinched_input_bound
    (A₀ A₁ C₀ C₁ τ : Matrix H H ℂ)
    (hA₀ : A₀.PosDef) (hA₁ : A₁.PosDef)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hA : A₀ + A₁ = τ) (hC : C₀ + C₁ = τ)
    (hτTr : rTr τ = 1)
    (α β T : ℝ) (hT : 0 < T) :
    T * (cappedInputCoefficient A₀ C₀ β T +
      cappedInputCoefficient A₁ C₁ α T) ≤
      quantumRelEntropy (reference C₀ C₁) (reference A₀ A₁) +
      matrixEntropy τ + 2 * Real.log 2 := by
  have h0 := raw_cross_ge_clipped hA₀ hC₀ hT (b := β)
  have h1 := raw_cross_ge_clipped hA₁ hC₁ hT (b := α)
  have hcap := (physical_entropy_bounds A₀ A₁ C₀ C₁ τ
    hA₀ hA₁ hC₀ hC₁ hA hC hτTr (1/2) (by norm_num) (by norm_num)).2.1
  have hcross :
      matrixCrossEntropy (reference A₀ A₁) (reference C₀ C₁) =
      -(Matrix.trace (C₀*CFC.log A₀)).re -
      (Matrix.trace (C₁*CFC.log A₁)).re := by
    simpa [matrixCrossEntropy, matrixLog, C003B.PositiveTrace.rTr, reference,
      blockState, CFC.log] using
      (block_crossEntropy hA₀.isHermitian hA₁.isHermitian C₀ C₁)
  have htrace : (Matrix.trace C₀).re + (Matrix.trace C₁).re = 1 := by
    simpa only [rTr, ← Complex.add_re, ← Matrix.trace_add, hC] using hτTr
  rw [relativeEntropy_eq_cross_sub_entropy, hcross]
  have hlogtrace : Real.log 2 * ((Matrix.trace C₀).re + (Matrix.trace C₁).re) = Real.log 2 := by
    rw [htrace]
    ring
  nlinarith [hlogtrace]

omit [Nonempty H] in
/-- The faithful-reference full physical pair: coherent comparison labels are
allowed, and pinching is justified by actual Umegaki DPI. -/
theorem faithful_physical_input_bound
    (R S : Matrix (Fin 2 × H) (Fin 2 × H) ℂ) (τ : Matrix H H ℂ)
    (hR : R.PosSemidef) (hS : S.PosDef)
    (hRτ : helperMarginal R = τ) (hSτ : helperMarginal S = τ)
    (hτTr : rTr τ = 1)
    (α β T : ℝ) (hT : 0 < T) :
    T * (cappedInputCoefficient (physicalLabelBlock S 0) (physicalLabelBlock R 0) β T +
      cappedInputCoefficient (physicalLabelBlock S 1) (physicalLabelBlock R 1) α T) ≤
      quantumRelEntropy R S + matrixEntropy τ + 2 * Real.log 2 := by
  let A₀ := physicalLabelBlock S 0
  let A₁ := physicalLabelBlock S 1
  let C₀ := physicalLabelBlock R 0
  let C₁ := physicalLabelBlock R 1
  have hA₀ : A₀.PosDef := physicalLabelBlock_posDef hS 0
  have hA₁ : A₁.PosDef := physicalLabelBlock_posDef hS 1
  have hC₀ : C₀.PosSemidef := hR.submatrix _
  have hC₁ : C₁.PosSemidef := hR.submatrix _
  have hA : A₀ + A₁ = τ := (physicalLabelBlock_sum S).trans hSτ
  have hC : C₀ + C₁ = τ := (physicalLabelBlock_sum R).trans hRτ
  have hblock := faithful_pinched_input_bound A₀ A₁ C₀ C₁ τ
    hA₀ hA₁ hC₀ hC₁ hA hC hτTr α β T hT
  have hpin : quantumRelEntropy (reference C₀ C₁) (reference A₀ A₁) ≤
      quantumRelEntropy R S := by
    rw [← labelReindex_quantumRelEntropy
      (reference_posSemidef hC₀ hC₁).isHermitian
      (reference_posDef hA₀ hA₁).isHermitian]
    rw [physicalPinch_coordinates, physicalPinch_coordinates]
    exact quantumRelEntropy_binaryPinch_le_psd_faithful R S hR hS
  exact hblock.trans (by linarith)


private lemma clippedRate_continuous (b T : ℝ) : Continuous (clippedRate b T) := by
  have hmax : Continuous (fun x : ℝ => max x (Real.exp (-b*T))) :=
    continuous_id.max continuous_const
  have hpos (x : ℝ) : max x (Real.exp (-b*T)) ≠ 0 :=
    (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)).ne'
  exact (hmax.log hpos).neg.div_const T

omit [Nonempty H] in
private lemma capped_pairing_tendsto {ι : Type*} {l : Filter ι}
    {A C : ι → Matrix H H ℂ} {A₀ C₀ : Matrix H H ℂ}
    (hA : Tendsto A l (𝓝 A₀)) (hC : Tendsto C l (𝓝 C₀))
    (hAH : ∀ i, (A i).IsHermitian) (hA₀H : A₀.IsHermitian)
    (b T : ℝ) :
    Tendsto (fun i => cappedInputCoefficient (A i) (C i) b T) l
      (𝓝 (cappedInputCoefficient A₀ C₀ b T)) := by
  have hG := C149.GraphEntropyExpansion.tendsto_cfc_continuous
    hA hAH hA₀H (clippedRate_continuous b T)
  simpa only [cappedInputCoefficient, clippedGenerator] using
    (C149.GraphEntropyExpansion.tendsto_real_trace (hC.mul hG))

omit [DecidableEq H] [Nonempty H] in
private lemma regularized_block_eq (τ : Matrix H H ℂ)
    (R : Matrix (Fin 2 × H) (Fin 2 × H) ℂ)
    (ε : ℝ) (b : Fin 2) :
    physicalLabelBlock (fixedHelperRegularize τ R ε) b =
      (1+ε)⁻¹ • (physicalLabelBlock R b + ε • ((1/2:ℝ) • τ)) := by
  ext i j
  have hn : fixedHelperNoise τ (b,i) (b,j) = ((1/2:ℝ) • τ) i j := by
    have hh := congrArg (fun M : Matrix H H ℂ => M i j) (fixedHelperNoise_blocks τ b)
    simpa only [physicalLabelBlock, Matrix.submatrix_apply] using hh
  simp only [physicalLabelBlock, fixedHelperRegularize, Matrix.submatrix_apply,
    Matrix.add_apply, Matrix.smul_apply]
  rw [hn]
  simp only [Matrix.smul_apply, smul_smul]

omit [DecidableEq H] [Nonempty H] in
private lemma regularized_block_tendsto (τ : Matrix H H ℂ)
    (R : Matrix (Fin 2 × H) (Fin 2 × H) ℂ) (b : Fin 2) :
    Tendsto (fun ε : ℝ => physicalLabelBlock (fixedHelperRegularize τ R ε) b)
      (𝓝[Set.Ioi 0] 0) (𝓝 (physicalLabelBlock R b)) := by
  have hε : Tendsto (fun ε : ℝ => ε) (𝓝[Set.Ioi 0] 0) (𝓝 (0:ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun ε : ℝ => (1+ε)⁻¹) (𝓝[Set.Ioi 0] 0) (𝓝 (1:ℝ)) := by
    simpa only [add_zero, inv_one] using
      ((tendsto_const_nhds (x := (1:ℝ))).add hε).inv₀ (by norm_num)
  have hh := hc.smul ((tendsto_const_nhds (x := physicalLabelBlock R b)).add
    (hε.smul (tendsto_const_nhds (x := ((1/2:ℝ) • τ)))))
  simpa only [regularized_block_eq, zero_smul, add_zero, one_smul] using hh

omit [DecidableEq H] [Nonempty H] in
private lemma regularized_block_hermitian (τ : Matrix H H ℂ)
    (hτ : τ.PosDef) (R : Matrix (Fin 2 × H) (Fin 2 × H) ℂ)
    (hR : R.PosSemidef) (ε : ℝ) (b : Fin 2) :
    (physicalLabelBlock (fixedHelperRegularize τ R ε) b).IsHermitian := by
  rw [regularized_block_eq]
  have hhalf : (((1/2:ℝ) • τ)).IsHermitian :=
    hτ.isHermitian.smul (IsSelfAdjoint.all (1/2:ℝ))
  exact ((hR.isHermitian.submatrix (fun i => (b,i))).add
    (hhalf.smul (IsSelfAdjoint.all (ε:ℝ)))).smul (IsSelfAdjoint.all ((1+ε)⁻¹:ℝ))


omit [Nonempty H] in
/-- Supported singular physical references are handled by genuine common
faithful-noise regularization at each fixed time, preserving the helper.
Unsupported pairs are excluded: their physical Umegaki cost is +infinity,
whereas the finite CFC-log value is not the extended divergence. -/
theorem supported_physical_input_bound
    (R S : Matrix (Fin 2 × H) (Fin 2 × H) ℂ) (τ : Matrix H H ℂ)
    (hτ : τ.PosDef) (hR : R.PosSemidef) (hS : S.PosSemidef)
    (hRτ : helperMarginal R = τ) (hSτ : helperMarginal S = τ)
    (hsupp : C003B.SupportedRegularization.KernelSupported R S hS)
    (hτTr : rTr τ = 1)
    (α β T : ℝ) (hT : 0 < T) :
    T * (cappedInputCoefficient (physicalLabelBlock S 0) (physicalLabelBlock R 0) β T +
      cappedInputCoefficient (physicalLabelBlock S 1) (physicalLabelBlock R 1) α T) ≤
      quantumRelEntropy R S + matrixEntropy τ + 2 * Real.log 2 := by
  let l : Filter ℝ := 𝓝[Set.Ioi 0] 0
  have hε : Tendsto (fun ε : ℝ => ε) l (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hεpos : ∀ᶠ ε : ℝ in l, 0 < ε := self_mem_nhdsWithin
  have hin : Tendsto
      (fun ε : ℝ => quantumRelEntropy
        (fixedHelperRegularize τ R ε) (fixedHelperRegularize τ S ε))
      l (𝓝 (quantumRelEntropy R S)) := by
    simpa only [fixedHelperRegularize] using
      (C003B.SupportedRegularization.tendsto_quantumRelEntropy_normalized_common_noise
        hR hS (fixedHelperNoise_posDef hτ) hsupp
        (fun ε : ℝ => ε) hεpos hε)
  have hA (b : Fin 2) := regularized_block_tendsto τ S b
  have hC (b : Fin 2) := regularized_block_tendsto τ R b
  have hp₀ := capped_pairing_tendsto (hA 0) (hC 0)
    (regularized_block_hermitian τ hτ S hS · 0)
    (hS.isHermitian.submatrix (fun i => (0,i))) β T
  have hp₁ := capped_pairing_tendsto (hA 1) (hC 1)
    (regularized_block_hermitian τ hτ S hS · 1)
    (hS.isHermitian.submatrix (fun i => (1,i))) α T
  have hL : Tendsto
      (fun ε : ℝ => T *
        (cappedInputCoefficient (physicalLabelBlock (fixedHelperRegularize τ S ε) 0)
          (physicalLabelBlock (fixedHelperRegularize τ R ε) 0) β T +
         cappedInputCoefficient (physicalLabelBlock (fixedHelperRegularize τ S ε) 1)
          (physicalLabelBlock (fixedHelperRegularize τ R ε) 1) α T))
      l
      (𝓝 (T * (cappedInputCoefficient (physicalLabelBlock S 0)
        (physicalLabelBlock R 0) β T +
        cappedInputCoefficient (physicalLabelBlock S 1)
        (physicalLabelBlock R 1) α T))) :=
    (tendsto_const_nhds (x := T)).mul (hp₀.add hp₁)
  have hRHS : Tendsto
      (fun ε : ℝ => quantumRelEntropy
        (fixedHelperRegularize τ R ε) (fixedHelperRegularize τ S ε) +
        matrixEntropy τ + 2 * Real.log 2)
      l
      (𝓝 (quantumRelEntropy R S + matrixEntropy τ + 2 * Real.log 2)) :=
    (hin.add tendsto_const_nhds).add tendsto_const_nhds
  apply le_of_tendsto_of_tendsto hL hRHS
  filter_upwards [hεpos] with ε he
  have hRF := C003B.SupportedRegularization.normalized_common_noise_posDef
    hR (fixedHelperNoise_posDef hτ) he
  have hSF := C003B.SupportedRegularization.normalized_common_noise_posDef
    hS (fixedHelperNoise_posDef hτ) he
  exact faithful_physical_input_bound
    (fixedHelperRegularize τ R ε) (fixedHelperRegularize τ S ε) τ
    hRF.posSemidef hSF
    (fixedHelperRegularize_marginal hRτ he)
    (fixedHelperRegularize_marginal hSτ he)
    hτTr α β T hT


omit [Nonempty H] in
/-- The moving physical pair input join along any common extracted
subsequence. Its normalized actual Umegaki cost is assumed to converge to the
specified source budget; this gives the manuscript-useful bound on X_G(C).
No output or H-profile assertion is contained here. -/
theorem supported_moving_input_limit
    (R S : ℕ → Matrix (Fin 2 × H) (Fin 2 × H) ℂ)
    (τ : Matrix H H ℂ) (time : ℕ → ℝ)
    (hτ : τ.PosDef) (hτTr : rTr τ = 1)
    (hR : ∀ k, (R k).PosSemidef) (hS : ∀ k, (S k).PosSemidef)
    (hRτ : ∀ k, helperMarginal (R k) = τ)
    (hSτ : ∀ k, helperMarginal (S k) = τ)
    (hsupp : ∀ k, C003B.SupportedRegularization.KernelSupported (R k) (S k) (hS k))
    (htimepos : ∀ k, 0 < time k) (htime : Tendsto time atTop atTop)
    (α β ξ : ℝ) (C₀ G₀ G₁ : Matrix H H ℂ)
    (hC₀ : Tendsto (fun k => physicalLabelBlock (R k) 0) atTop (𝓝 C₀))
    (hG₀ : Tendsto (fun k => clippedGenerator (physicalLabelBlock (S k) 0) β (time k))
      atTop (𝓝 G₀))
    (hG₁ : Tendsto (fun k => clippedGenerator (physicalLabelBlock (S k) 1) α (time k))
      atTop (𝓝 G₁))
    (hcost : Tendsto (fun k => quantumRelEntropy (R k) (S k) / time k)
      atTop (𝓝 ξ)) :
    rTr (C₀*G₀) + rTr ((τ-C₀)*G₁) ≤ ξ := by
  have hC₁eq (k : ℕ) :
      physicalLabelBlock (R k) 1 = τ - physicalLabelBlock (R k) 0 := by
    have hh := (physicalLabelBlock_sum (R k)).trans (hRτ k)
    rw [← hh]
    module
  have hC₁ : Tendsto (fun k => physicalLabelBlock (R k) 1) atTop (𝓝 (τ-C₀)) := by
    simpa only [hC₁eq] using (tendsto_const_nhds (x := τ)).sub hC₀
  have hpair₀ := C149.GraphEntropyExpansion.tendsto_real_trace (hC₀.mul hG₀)
  have hpair₁ := C149.GraphEntropyExpansion.tendsto_real_trace (hC₁.mul hG₁)
  have hX : Tendsto
      (fun k => cappedInputCoefficient (physicalLabelBlock (S k) 0)
          (physicalLabelBlock (R k) 0) β (time k) +
        cappedInputCoefficient (physicalLabelBlock (S k) 1)
          (physicalLabelBlock (R k) 1) α (time k))
      atTop (𝓝 (rTr (C₀*G₀) + rTr ((τ-C₀)*G₁))) := by
    simpa only [cappedInputCoefficient, clippedGenerator, rTr] using hpair₀.add hpair₁
  let K : ℝ := matrixEntropy τ + 2 * Real.log 2
  have hTinv : Tendsto (fun k => (time k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp htime
  have hKover : Tendsto (fun k => K / time k) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := K)).mul hTinv
  have hupper : Tendsto
      (fun k => quantumRelEntropy (R k) (S k) / time k + K / time k)
      atTop (𝓝 ξ) := by
    simpa only [add_zero] using hcost.add hKover
  apply le_of_tendsto_of_tendsto hX hupper
  filter_upwards [] with k
  have hf := supported_physical_input_bound (R k) (S k) τ hτ
    (hR k) (hS k) (hRτ k) (hSτ k) (hsupp k)
    hτTr α β (time k) (htimepos k)
  have hform : quantumRelEntropy (R k) (S k) / time k + K / time k =
      (quantumRelEntropy (R k) (S k) + K) / time k := by ring
  rw [hform]
  apply (le_div_iff₀ (htimepos k)).mpr
  dsimp [K]
  nlinarith



end C149.PhysicalInputJoin
