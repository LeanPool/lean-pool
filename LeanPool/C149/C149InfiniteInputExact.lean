/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149InfiniteInputBudget
public import LeanPool.C149.C149FaithfulProfileTransport

/-! Large-cost product calibration and its actual saturated output at fixed
controls. The raw rate scale is unbounded; no compact-scale uniformity or
finite-input-ratio theorem is extrapolated to infinity. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace C149.InfiniteInputExact
open C149.DRE41.ExactInputCalibration C149.DRE41.InputUmegaki
open C149.DRE41.InputLog C149.DRE41.InputSandwich C149.DRE41.PhysicalWitness
open C149.DRE44.ProductPhysicalLower C149.DRE41.FixedOutputUmegaki
open C149.DRE41.NoisyOutputOrder C149.DRE44.QubitFaithfulExactLower
open C003B.QuantumEntropy C003B.PositiveTrace
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

omit [Nonempty H] in
lemma full_regularized_coefficient (tau : Matrix H H ℂ) (ht : trace tau = 1) (T : ℝ) :
    inputCoefficient (regularizedBlock tau tau (comparisonNoise T))
        (1 : Matrix H H ℂ) (fun _ => (3:ℝ)) +
      inputCoefficient (regularizedBlock tau (tau-tau) (comparisonNoise T))
        (0 : Matrix H (Fin 0) ℂ) (fun _ => (3:ℝ)) = 3*(1-comparisonNoise T/2) := by
  rw [regularizedCoefficient_twoBlocks,product_rawInputCoefficient tau ht 3 3,
    inputCoefficient_const,inputCoefficient_const]
  simp [C149.DRE43Completion.mass_eq_compressed_trace,C003B.BlockGap.rTr,ht]
  ring

omit [Nonempty H] in
/-- One tail controls the unbounded half-line of raw scales, retaining the
exact regularized coefficient. The residual is independent of the scale. -/
theorem product_large_scale_data (tau : Matrix H H ℂ) (htau : tau.PosDef)
    (ht : trace tau = 1) :
    ∃ K : ℝ, 0≤K ∧ ∀ᶠ T : ℝ in atTop,
      0<T ∧ 0<3*(1-comparisonNoise T/2) ∧ 3*(1-comparisonNoise T/2)≤3 ∧
      FaithfulWithMarginal (comparisonState tau tau T) tau ∧
      (∀ h : ℝ,1≤h → FaithfulWithMarginal (productReference tau 3 3 h T) tau) ∧
      (∀ h : ℝ,1≤h → |physicalInputCost (CFC.sqrt tau) tau tau
        (1 : Matrix H H ℂ) (0 : Matrix H (Fin 0) ℂ)
        (fun _ => 3) (fun _ => 3) T h-T*h*(3*(1-comparisonNoise T/2))|≤K) ∧
      ContinuousOn (physicalInputCost (CFC.sqrt tau) tau tau
        (1 : Matrix H H ℂ) (0 : Matrix H (Fin 0) ℂ)
        (fun _ => 3) (fun _ => 3) T) (Set.Ici 1) := by
  obtain ⟨m,M,hm,hmM,hfloor,hceil⟩ :=
    C149.GraphEntropyExpansion.faithful_noise_bounds htau
  have hS : (CFC.sqrt tau).IsHermitian := (CFC.sqrt_nonneg tau).posSemidef.isHermitian
  have hSS : CFC.sqrt tau*CFC.sqrt tau=tau := by
    simpa only [pow_two] using CFC.sq_sqrt tau htau.posSemidef.nonneg
  obtain ⟨Ks,hKs,hself⟩ := comparison_selfEntropy_bounded htau.isHermitian htau.isHermitian
  refine ⟨Ks+errorConstant m M,add_nonneg hKs (errorConstant_nonneg m M),?_⟩
  have hsmall := eventually_exponential_small (fun _ : Unit => (3:ℝ))
    (fun _ => by norm_num) (show 0 < min 1 (m/2) by positivity)
  filter_upwards [hself,hsmall,comparisonNoise_eventually,
    comparisonState_faithful_eventually htau ht htau.posSemidef le_rfl,
    eventually_gt_atTop (0:ℝ)] with T hs hd heta hcomp hT
  have hds (h : ℝ) (hh : 1≤h) (j : H) :
      Real.exp (-T*scaledRates h (fun _ : H => (3:ℝ)) j) ≤ min 1 (m/2) := by
    apply (Real.exp_le_exp.mpr (show -T*scaledRates h (fun _ : H => (3:ℝ)) j≤-T*3 by
      dsimp [scaledRates]; nlinarith)).trans (hd ())
  have hempty (h : ℝ) (hh : 1≤h) (j : Fin 0) :
      Real.exp (-T*scaledRates h (fun _ : Fin 0 => (3:ℝ)) j) ≤ min 1 (m/2) := Fin.elim0 j
  have href (h : ℝ) (hh : 1≤h) :
      FaithfulWithMarginal (productReference tau 3 3 h T) tau :=
    physicalState_faithful_scaled (fun _ => 3) (fun _ => 3) T h hm (hm.le.trans hmM)
      hS hSS htau ht (by simp) emptyFrame_isometry (by simp) hfloor hceil
      (hds h hh) (hempty h hh)
  refine ⟨hT,by nlinarith [heta.2],by nlinarith [heta.1],hcomp,href,?_,?_⟩
  · intro h hh
    have hp := physicalInputCost_pointwise_bound
      (U₀ := (1 : Matrix H H ℂ)) (U₁ := (0 : Matrix H (Fin 0) ℂ))
      (C₀ := tau) (fun _ : H => (3:ℝ))
      (fun _ : Fin 0 => (3:ℝ)) T h hm (hm.le.trans hmM) hS hSS htau ht
      (by simp) emptyFrame_isometry (by simp) hfloor hceil htau.posSemidef le_rfl
      heta.1 heta.2 (hds h hh) (hempty h hh) hs
    rwa [full_regularized_coefficient tau ht T] at hp
  · intro h hh
    have hcont := continuous_physicalState_scale (CFC.sqrt tau) tau
      (1 : Matrix H H ℂ) (0 : Matrix H (Fin 0) ℂ)
      (fun _ => (3:ℝ)) (fun _ => (3:ℝ)) T
    unfold physicalInputCost
    apply C149.PrescribedGraphEntropy.tendsto_quantumRelEntropy tendsto_const_nhds
      (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hcomp.1 (href h hh).1
    · exact Eventually.of_forall (fun _ => hcomp.1)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (href z hz).1

omit [Nonempty H] in
/-- Actual faithful same-helper exact-cost references exist on an unbounded
scale half-line when the requested input/time tends to infinity. -/
theorem exists_product_infinite_exact_scale (tau : Matrix H H ℂ) (htau : tau.PosDef)
    (ht : trace tau = 1) (x : ℝ → ℝ)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop atTop) :
    ∃ h : ℝ → ℝ, (∀ T,1≤h T) ∧ ∀ᶠ T : ℝ in atTop,
      FaithfulWithMarginal (comparisonState tau tau T) tau ∧
      FaithfulWithMarginal (productReference tau 3 3 (h T) T) tau ∧
      quantumRelEntropy (comparisonState tau tau T) (productReference tau 3 3 (h T) T)=x T := by
  classical
  obtain ⟨K,hK,hdata⟩ := product_large_scale_data tau htau ht
  have hex : ∀ᶠ T : ℝ in atTop, ∃ h : ℝ,1≤h ∧
      FaithfulWithMarginal (comparisonState tau tau T) tau ∧
      FaithfulWithMarginal (productReference tau 3 3 h T) tau ∧
      quantumRelEntropy (comparisonState tau tau T) (productReference tau 3 3 h T)=x T := by
    filter_upwards [hdata,hx.eventually (eventually_ge_atTop (4:ℝ)),
      eventually_ge_atTop K] with T hd hxT hTK
    obtain ⟨hT,ha,hac,hcomp,href,hbound,hcont⟩ := hd
    let a := 3*(1-comparisonNoise T/2)
    let X := physicalInputCost (CFC.sqrt tau) tau tau (1 : Matrix H H ℂ)
      (0 : Matrix H (Fin 0) ℂ) (fun _ => 3) (fun _ => 3) T
    let b : ℝ := 1+(|x T|+K)/(T*a)
    have hTa : 0<T*a := mul_pos hT ha
    have hb : 1≤b := le_add_of_nonneg_right
      (div_nonneg (add_nonneg (abs_nonneg _) hK) hTa.le)
    have hX1 : X 1≤x T := by
      have hu := (abs_le.mp (hbound 1 le_rfl)).2
      have hx4 : 4*T≤x T := (le_div_iff₀ hT).mp hxT
      change X 1-T*1*a≤K at hu
      have hTa3 : T*a≤T*3 := mul_le_mul_of_nonneg_left hac hT.le
      linarith
    have hXb : x T≤X b := by
      have hlo := (abs_le.mp (hbound b hb)).1
      have he : T*b*a=T*a+|x T|+K := by
        dsimp [b]
        field_simp [hT.ne', show a ≠ 0 from ha.ne']
        ring
      change -(K)≤X b-T*b*a at hlo
      rw [he] at hlo
      linarith [le_abs_self (x T)]
    obtain ⟨h,hh,he⟩ := intermediate_value_Icc hb
      (hcont.mono (show Set.Icc 1 b ⊆ Set.Ici 1 from fun z hz => hz.1)) ⟨hX1,hXb⟩
    exact ⟨h,hh.1,hcomp,href h hh.1,he⟩
  let good T := ∃ h : ℝ,1≤h ∧
    FaithfulWithMarginal (comparisonState tau tau T) tau ∧
    FaithfulWithMarginal (productReference tau 3 3 h T) tau ∧
    quantumRelEntropy (comparisonState tau tau T) (productReference tau 3 3 h T)=x T
  let h T := if hg : good T then Classical.choose hg else 1
  refine ⟨h,?_,?_⟩
  · intro T
    by_cases hg : good T
    · simpa only [h,dite_eq_left hg] using (Classical.choose_spec hg).1
    · simp [h,hg]
  · filter_upwards [hex] with T hg
    have hs := (Classical.choose_spec hg).2
    change good T at hg
    change _ ∧ _ ∧ _
    simpa only [h,dite_eq_left hg] using hs

/-- Every scale path h>=1 has the same capped physical output. The order
constants precede the unbounded scale; both models have the literal fixed caps.
This is stronger than, and does not use, the earlier h(T)->1 transfer. -/
theorem product_unbounded_scale_output (tau : Matrix H H ℂ) (htau : tau.PosDef)
    (ht : trace tau = 1)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (h : ℝ → ℝ) (hh : ∀ T, 1 ≤ h T) :
    Tendsto (fun T => quantumRelEntropy (comparisonOutput tau tau sigma0 sigma1 T)
      (productNoisyReference tau 3 3 sigma0 sigma1 (h T) T)/T)
      atTop (𝓝 (3/2:ℝ)) := by
  obtain ⟨m,M,hm,hmM,hfloor,hceil⟩ :=
    C149.GraphEntropyExpansion.faithful_noise_bounds htau
  have hS : (CFC.sqrt tau).IsHermitian := (CFC.sqrt_nonneg tau).posSemidef.isHermitian
  have hSS : CFC.sqrt tau*CFC.sqrt tau=tau := by
    simpa only [pow_two] using CFC.sq_sqrt tau htau.posSemidef.nonneg
  obtain ⟨L,hL,U,hU,hpoint⟩ := C149.DRE41.UniformOutputOrder.physical_capped_uniform_rates
    (U₀ := (1 : Matrix H H ℂ)) (U₁ := (0 : Matrix H (Fin 0) ℂ))
    (canonicalQubitFrame_isUnit (by norm_num : (0:ℝ)<1/2) (by norm_num))
    (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<2) (by norm_num : (1:ℝ)≤2)
    hkappa hK hm (hm.trans_le hmM) hS hSS htau
    (by simp) emptyFrame_isometry (by simp) hfloor hceil
  let B (T : ℝ) := cappedOutputModel (canonicalQubitFrame (1/2))
    (1 : Matrix H H ℂ) (0 : Matrix H (Fin 0) ℂ)
    (fun _ => (3:ℝ)) (fun _ => (3:ℝ)) 1 2 T
  let Nh (T : ℝ) := productNoisyReference tau 3 3 sigma0 sigma1 (h T) T
  let N1 (T : ℝ) := productNoisyReference tau 3 3 sigma0 sigma1 1 T
  have hsmall := eventually_exponential_small (fun _ : Unit => (3:ℝ))
    (fun _ => by norm_num) (show 0 < min 1 (m/2) by positivity)
  have hsmall1 := eventually_exponential_small (fun _ : Unit => (1:ℝ))
    (fun _ => by norm_num) (show (0:ℝ)<1/2 by norm_num)
  have hsmall2 := eventually_exponential_small (fun _ : Unit => (2:ℝ))
    (fun _ => by norm_num) (show (0:ℝ)<1/2 by norm_num)
  have horder : ∀ᶠ T : ℝ in atTop, ∀ z : ℝ,1≤z →
      L • B T≤productNoisyReference tau 3 3 sigma0 sigma1 z T ∧
      productNoisyReference tau 3 3 sigma0 sigma1 z T≤U • B T := by
    filter_upwards [hnoise,hsmall,hsmall1,hsmall2,eventually_ge_atTop (0:ℝ)]
      with T hn hd hd1 hd2 hT z hz
    have hd0 (j : H) : 0≤Real.exp (-T*scaledRates z (fun _ : H => (3:ℝ)) j) ∧
        Real.exp (-T*scaledRates z (fun _ : H => (3:ℝ)) j) ≤ min 1 (m/2) := by
      refine ⟨(Real.exp_pos _).le,?_⟩
      exact (Real.exp_le_exp.mpr (show -T*scaledRates z (fun _ : H => (3:ℝ)) j≤-T*3 by
        dsimp [scaledRates]; nlinarith)).trans (hd ())
    have hp := hpoint (scaledRates z (fun _ : H => (3:ℝ)))
      (scaledRates z (fun _ : Fin 0 => (3:ℝ))) T (sigma0 T) (sigma1 T) hT hd0
      (fun j => Fin.elim0 j) (hd1 ()) (hd2 ())
      hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2.1
      hn.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2
    have hcap2 : min (z*3) (2:ℝ)=2 := min_eq_right (by linarith)
    have hcap1 : min (z*3) (1:ℝ)=1 := min_eq_right (by linarith)
    simpa only [B,cappedOutputModel,productNoisyReference,physicalOutput,actualReference₀,
      scaledRates,hcap1,hcap2,show min (3:ℝ) 2=2 by norm_num,
      show min (3:ℝ) 1=1 by norm_num] using hp
  have hB : ∀ᶠ T : ℝ in atTop,(B T).PosDef := Eventually.of_forall (fun T =>
    C149.DRE41.PhysicalOutputLog.cappedOutputModel_posDef (canonicalQubitFrame (1/2))
      (canonicalQubitFrame_isUnit (by norm_num) (by norm_num))
      (1 : Matrix H H ℂ) (0 : Matrix H (Fin 0) ℂ) (by simp) emptyFrame_isometry
      (fun _ => 3) (fun _ => 3) 1 2 T)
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
  have hR := comparisonOutput_tendsto tau tau (1/2) 1 2 kappa K
    (by norm_num) (by norm_num) sigma0 sigma1 hnoise
  have htrace := ((Complex.continuous_re.comp continuous_id.matrix_trace).tendsto _).comp
    (hR.mul hd)
  have ht0 : Tendsto (fun T => (trace (comparisonOutput tau tau sigma0 sigma1 T *
      ((-(T⁻¹)) • (CFC.log (Nh T)-CFC.log (N1 T))))).re) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,mul_zero,trace_zero,Complex.zero_re] using htrace
  have hf := (source_physicalOutput_Umegaki
    (τ := tau) (C₀ := tau) (U₀ := (1 : Matrix H H ℂ))
    (U₁ := (0 : Matrix H (Fin 0) ℂ)) (fun _ : H => (3:ℝ))
    (fun _ : Fin 0 => (3:ℝ)) (fun _ => by norm_num) (fun _ => by norm_num)
    (1/2) (by norm_num) (by norm_num) sigma0 sigma1 (by norm_num) (by norm_num)
    hkappa hK htau ht (by simp) emptyFrame_isometry (by simp) htau.posSemidef le_rfl hnoise).2
  have he : (fun _ : Fin 0 => (3:ℝ))=(fun _ : Fin 0 => (1:ℝ)) := by
    funext j
    exact Fin.elim0 j
  rw [he,product_nativeY tau ht (1/2) 3 1 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)] at hf
  have hf' : Tendsto (fun T => quantumRelEntropy (comparisonOutput tau tau sigma0 sigma1 T)
      (N1 T)/T) atTop (𝓝 (3/2:ℝ)) := by
    have hN1 : N1 = physicalOutput (CFC.sqrt tau) tau
        (1 : Matrix H H ℂ) (0 : Matrix H (Fin 0) ℂ)
        (fun _ => (3:ℝ)) (fun _ => (1:ℝ)) sigma0 sigma1 := by
      funext T
      dsimp only [N1,productNoisyReference]
      congr 1
      · funext j
        exact one_mul _
      · funext j
        exact Fin.elim0 j
    rw [hN1]
    convert hf using 1
    norm_num
  have hsum := hf'.add ht0
  simp only [add_zero] at hsum
  convert hsum using 1
  funext T
  simp only [quantumRelEntropy,matrixLog,CFC.log,C003B.PositiveTrace.rTr,
    Matrix.mul_sub,trace_sub,Complex.sub_re,Matrix.mul_smul,trace_smul,
    Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,div_eq_mul_inv,Nh]
  ring

/-- An actual faithful exact-cost physical family supplies epsilon witnesses
for either source input convention along any divergent normalized-input path. -/
theorem product_infinite_input_eventual_eps_witnesses
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (ht : trace tau = 1)
    (mode : C149.DRE44.PhysicalProfileSupremum.InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop atTop) :
    ∀ eps : ℝ,0<eps → ∀ᶠ T : ℝ in atTop,
      ∃ P ∈ C149.DRE44.FaithfulProfileDomain.faithfulAdmissiblePairs tau mode (x T),
        (3/2:ℝ)-eps≤C149.DRE44.PhysicalProfileSupremum.noisyOutputValue
          (sigma0 T) (sigma1 T) P/T := by
  obtain ⟨h,hh,hev⟩ := exists_product_infinite_exact_scale tau htau ht x hx
  have hout := product_unbounded_scale_output tau htau ht sigma0 sigma1 hkappa hK hnoise h hh
  intro eps heps
  have hlower := (tendsto_order.mp hout).1 ((3/2:ℝ)-eps) (sub_lt_self _ heps)
  filter_upwards [hev,hlower] with T he hl
  obtain ⟨P,hP,hPA,hPB⟩ := C149.DRE44.FaithfulProfileDomain.faithful_exact_admissible
    tau mode _ _ he.1 he.2.1 (x T) he.2.2
  refine ⟨P,hP,?_⟩
  rw [C149.DRE44.PhysicalProfileSupremum.noisyOutputValue,hPA,hPB]
  exact hl.le

/-- Source infinity endpoint for all four exact/budget, faithful/supported
physical profiles, for every N fixed before the noise limit at the fixed controls.
The exact lower uses the new unbounded raw-scale calibration at the SAME x(T).
The upper does not assume any normalized input bound. -/
theorem physical_infinite_input_tendsto
    (N : ℕ) (hN : 0 < N)
    (mode : C149.DRE44.PhysicalProfileSupremum.InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop atTop) :
    Tendsto (fun T => C149.DRE44.FaithfulProfileDomain.faithfulNoisyProfile
      (sigma0 T) (sigma1 T) (C149.TwoEigenvalueGeometricWrapper.repeatedHelper N (4/5) (1/5))
      mode (x T)/T) atTop (𝓝 (3/2:ℝ)) ∧
    Tendsto (fun T => C149.DRE44.PhysicalProfileSupremum.noisyProfile
      (sigma0 T) (sigma1 T) (C149.TwoEigenvalueGeometricWrapper.repeatedHelper N (4/5) (1/5))
      mode (x T)/T) atTop (𝓝 (3/2:ℝ)) := by
  let : NeZero N := ⟨hN.ne'⟩
  let tau := C149.TwoEigenvalueGeometricWrapper.repeatedHelper N (4/5) (1/5)
  have htau := C149.TwoEigenvalueGeometricWrapper.repeatedHelper_posDef
    N hN (4/5) (1/5) (by norm_num) (by norm_num)
  have ht := C149.RepeatedAllocationLower.repeatedHelper_trace_one hN
  have hb := (C149.DRE44.FaithfulProfileDomain.sourceNoise_outputValues_bddAbove
    tau htau ht (1/2) 1 2 kappa K hkappa sigma0 sigma1 hnoise mode x).mono (fun _ h => h.1)
  have hl := product_infinite_input_eventual_eps_witnesses tau htau ht mode
    sigma0 sigma1 hkappa hK hnoise x hx
  have hu := C149.InfiniteInputUpper.physical_profile_saturation_limsup N hN mode
    sigma0 sigma1 hkappa hK hnoise x
  have hf :=
    C149.DRE44.FaithfulProfileDomain.faithfulProfile_tendsto_of_witnesses_and_supported_limsup
      tau mode x sigma0 sigma1 hb (3/2) hl hu
  refine ⟨hf,?_⟩
  have hlo : ((3/2:ℝ):EReal)≤Filter.liminf
      (fun T => (C149.DRE44.PhysicalProfileSupremum.noisyProfile
        (sigma0 T) (sigma1 T) tau mode (x T)/T:EReal)) atTop := by
    apply C149.DRE44.QubitPhysicalProfileLower.ereal_le_liminf_of_eventual_eps_lower
    intro eps heps
    filter_upwards [hl eps heps,hb,eventually_gt_atTop (0:ℝ)] with T hlow hbT hT
    obtain ⟨P,hP,hPL⟩ := hlow
    have hs := C149.DRE44.FaithfulProfileDomain.faithfulWitness_normalized_sandwich
      _ _ _ _ _ _ hT P hP hbT
    exact hPL.trans (hs.1.trans hs.2)
  exact EReal.tendsto_coe.mp (tendsto_of_le_liminf_of_limsup_le hlo hu)

/-- Public all-four-variant infinity theorem in the same StateDomain/InputMode
interface used for the finite-input profile theorem. -/
theorem four_variant_infinite_input_tendsto
    (domain : C149.FaithfulAllocationComplete.StateDomain)
    (mode : C149.DRE44.PhysicalProfileSupremum.InputMode)
    (N : ℕ) (hN : 0 < N)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop atTop) :
    Tendsto (fun T => C149.FaithfulAllocationComplete.physicalProfile domain
      (sigma0 T) (sigma1 T) (C149.TwoEigenvalueGeometricWrapper.repeatedHelper N (4/5) (1/5))
      mode (x T)/T) atTop (𝓝 (3/2:ℝ)) := by
  have hp := physical_infinite_input_tendsto N hN mode sigma0 sigma1 hkappa hK hnoise x hx
  cases domain with
  | supported => exact hp.2
  | faithful => exact hp.1

/-- The same source infinity endpoint in the manuscript's literal Fin2 qubit
helper coordinates, transporting the actual full coherent input domains. -/
theorem four_variant_qubit_infinite_input_tendsto
    (domain : C149.FaithfulAllocationComplete.StateDomain)
    (mode : C149.DRE44.PhysicalProfileSupremum.InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop atTop) :
    Tendsto (fun T => C149.FaithfulAllocationComplete.physicalProfile domain (sigma0 T) (sigma1 T)
      (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (3/2:ℝ)) := by
  have he : (fun T => C149.FaithfulAllocationComplete.physicalProfile domain (sigma0 T) (sigma1 T)
      (C149.TwoEigenvalueGeometricWrapper.repeatedHelper 1 (4/5) (1/5)) mode (x T)/T) =ᶠ[atTop]
      (fun T => C149.FaithfulAllocationComplete.physicalProfile domain (sigma0 T) (sigma1 T)
      (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T) := by
    filter_upwards [hnoise] with T hT
    rw [←C149.DRE44.NoisyProfileIndexTransport.tau_reindex_repeatedHelper]
    rw [C149.FaithfulProfileTransport.physicalProfile_reindex domain
      C149.DRE44.NoisyProfileIndexTransport.qubitHelperEquiv (sigma0 T) (sigma1 T)
      hT.1 hT.2.1]
  exact (four_variant_infinite_input_tendsto domain mode 1 (by norm_num) sigma0 sigma1
    hkappa hK hnoise x hx).congr' he


end C149.InfiniteInputExact
