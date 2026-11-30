/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149FullInfiniteInputLower

/-!
The physical output cap for the product witness along arbitrary unbounded input scales.
-/

@[expose] public section

noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace C149.FullInfiniteInputLower
open C149.DRE41.ExactInputCalibration C149.DRE41.InputUmegaki
open C149.DRE41.InputLog C149.DRE41.InputSandwich C149.DRE41.PhysicalWitness
open C149.DRE44.ProductPhysicalLower C149.DRE41.FixedOutputUmegaki
open C149.DRE41.NoisyOutputOrder C149.DRE44.QubitFaithfulExactLower
open C003B.QuantumEntropy C003B.PositiveTrace
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
/-- Every scale path h>=1 has the same capped physical output. The order
constants precede the unbounded scale; both models have the literal fixed caps.
This is stronger than, and does not use, the earlier h(T)->1 transfer. -/
theorem product_unbounded_scale_output (tau : Matrix H H ℂ) (htau : tau.PosDef)
    (ht : trace tau = 1) (c alpha beta : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (ha : 0 < alpha) (hab : alpha ≤ beta)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (h : ℝ → ℝ) (hh : ∀ T, 1 ≤ h T) :
    Tendsto (fun T => quantumRelEntropy (comparisonOutput tau tau sigma0 sigma1 T)
      (productNoisyReference tau beta beta sigma0 sigma1 (h T) T)/T)
      atTop (𝓝 ((1-c^2)*beta)) := by
  have hb : 0<beta := ha.trans_le hab
  obtain ⟨m,M,hm,hmM,hfloor,hceil⟩ :=
    C149.GraphEntropyExpansion.faithful_noise_bounds htau
  have hS : (CFC.sqrt tau).IsHermitian := (CFC.sqrt_nonneg tau).posSemidef.isHermitian
  have hSS : CFC.sqrt tau*CFC.sqrt tau=tau := by
    simpa only [pow_two] using CFC.sq_sqrt tau htau.posSemidef.nonneg
  obtain ⟨L,hL,U,hU,hpoint⟩ := C149.DRE41.UniformOutputOrder.physical_capped_uniform_rates
    (U₀ := (1 : Matrix H H ℂ)) (U₁ := (0 : Matrix H (Fin 0) ℂ))
    (canonicalQubitFrame_isUnit hc hc1) ha hb hab
    hkappa hK hm (hm.trans_le hmM) hS hSS htau
    (by simp) emptyFrame_isometry (by simp) hfloor hceil
  let B (T : ℝ) := cappedOutputModel (canonicalQubitFrame c)
    (1 : Matrix H H ℂ) (0 : Matrix H (Fin 0) ℂ)
    (fun _ => beta) (fun _ => beta) alpha beta T
  let Nh (T : ℝ) := productNoisyReference tau beta beta sigma0 sigma1 (h T) T
  let N1 (T : ℝ) := productNoisyReference tau beta beta sigma0 sigma1 1 T
  have hsmall := eventually_exponential_small (fun _ : Unit => beta)
    (fun _ => hb) (show 0 < min 1 (m/2) by positivity)
  have hsmall1 := eventually_exponential_small (fun _ : Unit => alpha)
    (fun _ => ha) (show (0:ℝ)<1/2 by norm_num)
  have hsmall2 := eventually_exponential_small (fun _ : Unit => beta)
    (fun _ => hb) (show (0:ℝ)<1/2 by norm_num)
  have horder : ∀ᶠ T : ℝ in atTop, ∀ z : ℝ,1≤z →
      L • B T≤productNoisyReference tau beta beta sigma0 sigma1 z T ∧
      productNoisyReference tau beta beta sigma0 sigma1 z T≤U • B T := by
    filter_upwards [hnoise,hsmall,hsmall1,hsmall2,eventually_ge_atTop (0:ℝ)]
      with T hn hd hd1 hd2 hT z hz
    have hd0 (j : H) : 0≤Real.exp (-T*scaledRates z (fun _ : H => beta) j) ∧
        Real.exp (-T*scaledRates z (fun _ : H => beta) j) ≤ min 1 (m/2) := by
      refine ⟨(Real.exp_pos _).le,?_⟩
      exact (Real.exp_le_exp.mpr (show -T*scaledRates z (fun _ : H => beta) j≤-T*beta by
        dsimp [scaledRates]
        exact mul_le_mul_of_nonpos_left (show beta≤z*beta by nlinarith) (neg_nonpos.mpr
          hT))).trans (hd ())
    have hp := hpoint (scaledRates z (fun _ : H => beta))
      (scaledRates z (fun _ : Fin 0 => beta)) T (sigma0 T) (sigma1 T) hT hd0
      (fun j => Fin.elim0 j) (hd1 ()) (hd2 ())
      hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2.1
      hn.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2
    have hzb : beta≤z*beta := by nlinarith
    have hcap2 : min (z*beta) beta=beta := min_eq_right hzb
    have hcap1 : min (z*beta) alpha=alpha := min_eq_right (hab.trans hzb)
    simpa only [B,cappedOutputModel,productNoisyReference,physicalOutput,actualReference₀,
      scaledRates,hcap1,hcap2,show min beta beta=beta from min_self _,
      show min beta alpha=alpha from min_eq_right hab] using hp
  have hB : ∀ᶠ T : ℝ in atTop,(B T).PosDef := Eventually.of_forall (fun T =>
    C149.DRE41.PhysicalOutputLog.cappedOutputModel_posDef (canonicalQubitFrame c)
      (canonicalQubitFrame_isUnit hc hc1)
      (1 : Matrix H H ℂ) (0 : Matrix H (Fin 0) ℂ) (by simp) emptyFrame_isometry
      (fun _ => beta) (fun _ => beta) alpha beta T)
  have hdh := C149.DRE41.PhysicalOutputLog.normalized_log_difference_tendsto_zero B Nh hB hL hU
    (horder.mono (fun T ho => ho (h T) (hh T)))
  have hd1 := C149.DRE41.PhysicalOutputLog.normalized_log_difference_tendsto_zero B N1 hB hL hU
    (horder.mono (fun T ho => ho 1 le_rfl))
  have hd : Tendsto (fun T => (-(T⁻¹)) • (CFC.log (Nh T)-CFC.log (N1 T)))
      atTop (𝓝 0) := by
    have hd := hdh.sub hd1
    simp only [sub_zero] at hd
    convert hd using 1
    funext T
    simp only [smul_sub]
    abel
  have hR := comparisonOutput_tendsto tau tau c alpha beta kappa K
    ha hb sigma0 sigma1 hnoise
  have htrace := ((Complex.continuous_re.comp continuous_id.matrix_trace).tendsto _).comp
    (hR.mul hd)
  have ht0 : Tendsto (fun T => (trace (comparisonOutput tau tau sigma0 sigma1 T *
      ((-(T⁻¹)) • (CFC.log (Nh T)-CFC.log (N1 T))))).re) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,mul_zero,trace_zero,Complex.zero_re] using htrace
  have hf := (source_physicalOutput_Umegaki
    (τ := tau) (C₀ := tau) (U₀ := (1 : Matrix H H ℂ))
    (U₁ := (0 : Matrix H (Fin 0) ℂ)) (fun _ : H => beta)
    (fun _ : Fin 0 => beta) (fun _ => hb) (fun _ => hb)
    c hc hc1 sigma0 sigma1 ha hab
    hkappa hK htau ht (by simp) emptyFrame_isometry (by simp) htau.posSemidef le_rfl hnoise).2
  have he : (fun _ : Fin 0 => beta)=(fun _ : Fin 0 => alpha) := by
    funext j
    exact Fin.elim0 j
  rw [he,product_nativeY tau ht c beta alpha beta hc.le hc1 hb ha hab, min_self] at hf
  have hf' : Tendsto (fun T => quantumRelEntropy (comparisonOutput tau tau sigma0 sigma1 T)
      (N1 T)/T) atTop (𝓝 ((1-c^2)*beta)) := by
    have hN1 : N1 = physicalOutput (CFC.sqrt tau) tau
        (1 : Matrix H H ℂ) (0 : Matrix H (Fin 0) ℂ)
        (fun _ => beta) (fun _ => alpha) sigma0 sigma1 := by
      funext T
      dsimp only [N1,productNoisyReference]
      congr 1
      · funext j
        exact one_mul _
      · funext j
        exact Fin.elim0 j
    rw [hN1]
    exact hf
  have hsum := hf'.add ht0
  simp only [add_zero] at hsum
  convert hsum using 1
  funext T
  simp only [quantumRelEntropy,matrixLog,CFC.log,C003B.PositiveTrace.rTr,
    Matrix.mul_sub,trace_sub,Complex.sub_re,Matrix.mul_smul,trace_smul,
    Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,div_eq_mul_inv,Nh]
  ring


end C149.FullInfiniteInputLower
