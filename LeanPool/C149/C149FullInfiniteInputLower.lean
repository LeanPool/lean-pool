/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149InfiniteInputExact

/-! Large-cost product calibration and its actual saturated output at fixed
controls. The raw rate scale is unbounded; no compact-scale uniformity or
finite-input-ratio theorem is extrapolated to infinity. -/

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

omit [Nonempty H] in
lemma full_regularized_coefficient (tau : Matrix H H ℂ) (ht : trace tau = 1) (r T : ℝ) :
    inputCoefficient (regularizedBlock tau tau (comparisonNoise T))
        (1 : Matrix H H ℂ) (fun _ => r) +
      inputCoefficient (regularizedBlock tau (tau-tau) (comparisonNoise T))
        (0 : Matrix H (Fin 0) ℂ) (fun _ => r) = r*(1-comparisonNoise T/2) := by
  rw [regularizedCoefficient_twoBlocks,product_rawInputCoefficient tau ht r r,
    inputCoefficient_const,inputCoefficient_const]
  simp [C149.DRE43Completion.mass_eq_compressed_trace,C003B.BlockGap.rTr,ht]
  ring

omit [Nonempty H] in
/-- One tail controls the unbounded half-line of raw scales, retaining the
exact regularized coefficient. The residual is independent of the scale. -/
theorem product_large_scale_data (tau : Matrix H H ℂ) (htau : tau.PosDef)
    (ht : trace tau = 1) (r : ℝ) (hr : 0 < r) :
    ∃ K : ℝ, 0≤K ∧ ∀ᶠ T : ℝ in atTop,
      0<T ∧ 0<r*(1-comparisonNoise T/2) ∧ r*(1-comparisonNoise T/2)≤r ∧
      FaithfulWithMarginal (comparisonState tau tau T) tau ∧
      (∀ h : ℝ,1≤h → FaithfulWithMarginal (productReference tau r r h T) tau) ∧
      (∀ h : ℝ,1≤h → |physicalInputCost (CFC.sqrt tau) tau tau
        (1 : Matrix H H ℂ) (0 : Matrix H (Fin 0) ℂ)
        (fun _ => r) (fun _ => r) T h-T*h*(r*(1-comparisonNoise T/2))|≤K) ∧
      ContinuousOn (physicalInputCost (CFC.sqrt tau) tau tau
        (1 : Matrix H H ℂ) (0 : Matrix H (Fin 0) ℂ)
        (fun _ => r) (fun _ => r) T) (Set.Ici 1) := by
  obtain ⟨m,M,hm,hmM,hfloor,hceil⟩ :=
    C149.GraphEntropyExpansion.faithful_noise_bounds htau
  have hS : (CFC.sqrt tau).IsHermitian := (CFC.sqrt_nonneg tau).posSemidef.isHermitian
  have hSS : CFC.sqrt tau*CFC.sqrt tau=tau := by
    simpa only [pow_two] using CFC.sq_sqrt tau htau.posSemidef.nonneg
  obtain ⟨Ks,hKs,hself⟩ := comparison_selfEntropy_bounded htau.isHermitian htau.isHermitian
  refine ⟨Ks+errorConstant m M,add_nonneg hKs (errorConstant_nonneg m M),?_⟩
  have hsmall := eventually_exponential_small (fun _ : Unit => r)
    (fun _ => hr) (show 0 < min 1 (m/2) by positivity)
  filter_upwards [hself,hsmall,comparisonNoise_eventually,
    comparisonState_faithful_eventually htau ht htau.posSemidef le_rfl,
    eventually_gt_atTop (0:ℝ)] with T hs hd heta hcomp hT
  have hds (h : ℝ) (hh : 1≤h) (j : H) :
      Real.exp (-T*scaledRates h (fun _ : H => r) j) ≤ min 1 (m/2) := by
    apply (Real.exp_le_exp.mpr (show -T*scaledRates h (fun _ : H => r) j≤-T*r by
      dsimp [scaledRates]
      apply mul_le_mul_of_nonpos_left (show r≤h*r by nlinarith)
      exact neg_nonpos.mpr hT.le)).trans (hd ())
  have hempty (h : ℝ) (hh : 1≤h) (j : Fin 0) :
      Real.exp (-T*scaledRates h (fun _ : Fin 0 => r) j) ≤ min 1 (m/2) := Fin.elim0 j
  have href (h : ℝ) (hh : 1≤h) :
      FaithfulWithMarginal (productReference tau r r h T) tau :=
    physicalState_faithful_scaled (fun _ => r) (fun _ => r) T h hm (hm.le.trans hmM)
      hS hSS htau ht (by simp) emptyFrame_isometry (by simp) hfloor hceil
      (hds h hh) (hempty h hh)
  refine ⟨hT,by nlinarith [heta.2],by nlinarith [heta.1],hcomp,href,?_,?_⟩
  · intro h hh
    have hp := physicalInputCost_pointwise_bound
      (U₀ := (1 : Matrix H H ℂ)) (U₁ := (0 : Matrix H (Fin 0) ℂ))
      (C₀ := tau) (fun _ : H => r)
      (fun _ : Fin 0 => r) T h hm (hm.le.trans hmM) hS hSS htau ht
      (by simp) emptyFrame_isometry (by simp) hfloor hceil htau.posSemidef le_rfl
      heta.1 heta.2 (hds h hh) (hempty h hh) hs
    rwa [full_regularized_coefficient tau ht r T] at hp
  · intro h hh
    have hcont := continuous_physicalState_scale (CFC.sqrt tau) tau
      (1 : Matrix H H ℂ) (0 : Matrix H (Fin 0) ℂ)
      (fun _ => r) (fun _ => r) T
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
    (ht : trace tau = 1) (r : ℝ) (hr : 0 < r) (x : ℝ → ℝ)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop atTop) :
    ∃ h : ℝ → ℝ, (∀ T,1≤h T) ∧ ∀ᶠ T : ℝ in atTop,
      FaithfulWithMarginal (comparisonState tau tau T) tau ∧
      FaithfulWithMarginal (productReference tau r r (h T) T) tau ∧
      quantumRelEntropy (comparisonState tau tau T) (productReference tau r r (h T) T)=x T := by
  classical
  obtain ⟨K,hK,hdata⟩ := product_large_scale_data tau htau ht r hr
  have hex : ∀ᶠ T : ℝ in atTop, ∃ h : ℝ,1≤h ∧
      FaithfulWithMarginal (comparisonState tau tau T) tau ∧
      FaithfulWithMarginal (productReference tau r r h T) tau ∧
      quantumRelEntropy (comparisonState tau tau T) (productReference tau r r h T)=x T := by
    filter_upwards [hdata,hx.eventually (eventually_ge_atTop (r+1)),
      eventually_ge_atTop K] with T hd hxT hTK
    obtain ⟨hT,ha,hac,hcomp,href,hbound,hcont⟩ := hd
    let a := r*(1-comparisonNoise T/2)
    let X := physicalInputCost (CFC.sqrt tau) tau tau (1 : Matrix H H ℂ)
      (0 : Matrix H (Fin 0) ℂ) (fun _ => r) (fun _ => r) T
    let b : ℝ := 1+(|x T|+K)/(T*a)
    have hTa : 0<T*a := mul_pos hT ha
    have hb : 1≤b := le_add_of_nonneg_right
      (div_nonneg (add_nonneg (abs_nonneg _) hK) hTa.le)
    have hX1 : X 1≤x T := by
      have hu := (abs_le.mp (hbound 1 le_rfl)).2
      have hx4 : (r+1)*T≤x T := (le_div_iff₀ hT).mp hxT
      change X 1-T*1*a≤K at hu
      have hTa3 : T*a≤T*r := mul_le_mul_of_nonneg_left hac hT.le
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
    FaithfulWithMarginal (productReference tau r r h T) tau ∧
    quantumRelEntropy (comparisonState tau tau T) (productReference tau r r h T)=x T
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


end C149.FullInfiniteInputLower
