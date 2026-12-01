/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149ProductPhysicalLower
public import LeanPool.C149.C149FixedAnchorSupport

/-! Actual faithful exact-helper qubit paths attaining the literal fixed-control H.
The optimizer is chosen from the literal scalar maximum, then the already
calibrated product or fixed-angle physical state is used on that same input path.
No optimized-profile limit is a premise. Faithfulness is only claimed eventually.
-/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace C149.DRE44.QubitFaithfulHPath
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.QubitPhysicalProfileLower
open C149.DRE44.QubitFaithfulExactLower C149.DRE44.ProductPhysicalLower
open C149.DRE41.NoisyOutputOrder C149.DRE41.PhysicalWitness
open C149.DRE41.InputUmegaki C149.DRE41.FixedOutputUmegaki
open C149.DRE41.ExactInputCalibration C149.DRE44OnePlane
open C003B.QuantumEntropy C003B.PositiveTrace

/-- Package an eventually faithful exact-helper physical path in the full
coherent PSDPair domain. Values before the faithful tail are harmless zero PSD
pairs; no all-time faithfulness or all-time input equality is claimed. -/
theorem exists_profile_path {H : Type*} [Fintype H] [DecidableEq H]
    (tau : Matrix H H ℂ)
    (A B : ℝ → Matrix (H ⊕ H) (H ⊕ H) ℂ) (x : ℝ → ℝ)
    (hev : ∀ᶠ T : ℝ in atTop, FaithfulWithMarginal (A T) tau ∧
      FaithfulWithMarginal (B T) tau ∧ quantumRelEntropy (A T) (B T) = x T) :
    ∃ P : ℝ → PSDPair H, ∀ᶠ T : ℝ in atTop,
      (P T).comparison.PosDef ∧ (P T).reference.PosDef ∧
      P T ∈ admissiblePairs tau .exact (x T) ∧
      (P T).comparison=toProfileMatrix (A T) ∧
      (P T).reference=toProfileMatrix (B T) := by
  classical
  let good (T : ℝ) : Prop := ∃ Q : PSDPair H,
    Q.comparison.PosDef ∧ Q.reference.PosDef ∧
    Q ∈ admissiblePairs tau .exact (x T) ∧
    Q.comparison=toProfileMatrix (A T) ∧ Q.reference=toProfileMatrix (B T)
  let P (T : ℝ) : PSDPair H := if h : good T then Classical.choose h
    else ⟨0,0,Matrix.PosSemidef.zero,Matrix.PosSemidef.zero⟩
  refine ⟨P,?_⟩
  filter_upwards [hev] with T hT
  obtain ⟨Q,hQ,hQA,hQB⟩ := faithful_exact_admissible tau .exact
    (A T) (B T) hT.1 hT.2.1 (x T) hT.2.2
  have hg : good T := ⟨Q,by rw [hQA]; exact toProfileMatrix_posDef hT.1.1,
    by rw [hQB]; exact toProfileMatrix_posDef hT.2.1.1,hQ,hQA,hQB⟩
  have hs := Classical.choose_spec hg
  simpa only [P,dite_eq_left hg] using hs

/-- A fixed-angle calibrated path is an actual faithful PSDPair family. -/
theorem exists_fixedZ_profile_path (z xi : ℝ)
    (hzlo : (16 / 25 : ℝ) ≤ z) (hzhi : z ≤ 1) (hxi : 0 < xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    ∃ P : ℝ → PSDPair (Fin 2),
      (∀ᶠ T : ℝ in atTop, (P T).comparison.PosDef ∧ (P T).reference.PosDef ∧
        P T ∈ admissiblePairs (tau (4/5) (1/5)) .exact (x T)) ∧
      Tendsto (fun T => noisyOutputValue (sigma0 T) (sigma1 T) (P T)/T)
        atTop (𝓝 (fixedZValue (4/5) (1/5) (1/2) 1 2 z xi)) := by
  obtain ⟨t,ht0,htHalf,htz,htm,hin,hout,h,hh,hev,houtlim⟩ :=
    exists_fixedZ_faithful_exact (4/5:ℝ) (1/5) (1/2) 1 2 z xi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num; exact hzlo) hzhi hxi sigma0 sigma1 hkappa hK hnoise x hx
  let A (T : ℝ) := comparisonState (tau (4/5) (1/5)) (C0 (4/5) (1/5) t) T
  let B (T : ℝ) := physicalState (CFC.sqrt (tau (4/5) (1/5))) (tau (4/5) (1/5))
    (F (4/5) (1/5) t) (W (4/5) (1/5) t)
    (scaledRates (h T) (fun _ => rawRate0 (4/5) (1/5) 1 z xi))
    (scaledRates (h T) (fun _ => rawRate1 1 z xi)) T
  have hAB : ∀ᶠ T : ℝ in atTop, FaithfulWithMarginal (A T) (tau (4/5) (1/5)) ∧
      FaithfulWithMarginal (B T) (tau (4/5) (1/5)) ∧ quantumRelEntropy (A T) (B T)=x T := by
    filter_upwards [hev] with T hT
    exact ⟨hT.2.1,hT.2.2.1,hT.2.2.2.1⟩
  obtain ⟨P,hP⟩ := exists_profile_path (tau (4/5) (1/5)) A B x hAB
  refine ⟨P,?_,?_⟩
  · filter_upwards [hP] with T hT
    exact ⟨hT.1,hT.2.1,hT.2.2.1⟩
  · apply Tendsto.congr' (f₁ := fun T => quantumRelEntropy
      (comparisonOutput (tau (4/5) (1/5)) (C0 (4/5) (1/5) t) sigma0 sigma1 T)
      (physicalOutput (CFC.sqrt (tau (4/5) (1/5))) (tau (4/5) (1/5))
        (F (4/5) (1/5) t) (W (4/5) (1/5) t)
        (scaledRates (h T) (fun _ => rawRate0 (4/5) (1/5) 1 z xi))
        (scaledRates (h T) (fun _ => rawRate1 1 z xi)) sigma0 sigma1 T)/T) _ houtlim
    filter_upwards [hP] with T hT
    rw [noisyOutputValue,hT.2.2.2.1,hT.2.2.2.2]
    rfl

/-- Product-branch calibrated actual faithful PSDPair path. -/
theorem exists_product_profile_path (xi : ℝ) (hxi : 0 < xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    ∃ P : ℝ → PSDPair (Fin 2),
      (∀ᶠ T : ℝ in atTop, (P T).comparison.PosDef ∧ (P T).reference.PosDef ∧
        P T ∈ admissiblePairs (tau (4/5) (1/5)) .exact (x T)) ∧
      Tendsto (fun T => noisyOutputValue (sigma0 T) (sigma1 T) (P T)/T)
        atTop (𝓝 ((3/4:ℝ)*min xi 2)) := by
  obtain ⟨htau,htrace⟩ := tau_faithful (4/5:ℝ) (1/5)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h,hh,hev,houtlim⟩ := exists_product_faithful_exact (tau (4/5) (1/5)) htau htrace
    (1/2) 1 2 xi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hxi sigma0 sigma1 hkappa hK hnoise x hx
  let A (T : ℝ) := comparisonState (tau (4/5) (1/5)) (tau (4/5) (1/5)) T
  let B (T : ℝ) := productReference (tau (4/5) (1/5)) xi 1 (h T) T
  have hAB : ∀ᶠ T : ℝ in atTop, FaithfulWithMarginal (A T) (tau (4/5) (1/5)) ∧
      FaithfulWithMarginal (B T) (tau (4/5) (1/5)) ∧ quantumRelEntropy (A T) (B T)=x T := by
    filter_upwards [hev] with T hT
    exact ⟨hT.2.1,hT.2.2.1,hT.2.2.2.1⟩
  obtain ⟨P,hP⟩ := exists_profile_path (tau (4/5) (1/5)) A B x hAB
  refine ⟨P,?_,?_⟩
  · filter_upwards [hP] with T hT
    exact ⟨hT.1,hT.2.1,hT.2.2.1⟩
  · have houtlim' : Tendsto (fun T => quantumRelEntropy
        (comparisonOutput (tau (4/5) (1/5)) (tau (4/5) (1/5)) sigma0 sigma1 T)
        (productNoisyReference (tau (4/5) (1/5)) xi 1 sigma0 sigma1 (h T) T)/T)
        atTop (𝓝 ((3/4:ℝ)*min xi 2)) := by
      convert houtlim using 1; norm_num
    apply Tendsto.congr' (f₁ := fun T => quantumRelEntropy
      (comparisonOutput (tau (4/5) (1/5)) (tau (4/5) (1/5)) sigma0 sigma1 T)
      (productNoisyReference (tau (4/5) (1/5)) xi 1 sigma0 sigma1 (h T) T)/T) _ houtlim'
    filter_upwards [hP] with T hT
    rw [noisyOutputValue,hT.2.2.2.1,hT.2.2.2.2]
    rfl

/-- For every positive ratio and arbitrary requested real-time input path,
an actual eventually faithful exact-helper pair attains the literal H.
The branch and compact angle maximizer are derived from scalar definitions. -/
theorem exists_faithful_H_path (xi : ℝ) (hxi : 0 < xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    ∃ P : ℝ → PSDPair (Fin 2),
      (∀ᶠ T : ℝ in atTop, (P T).comparison.PosDef ∧ (P T).reference.PosDef ∧
        P T ∈ admissiblePairs (tau (4/5) (1/5)) .exact (x T)) ∧
      Tendsto (fun T => noisyOutputValue (sigma0 T) (sigma1 T) (P T)/T)
        atTop (𝓝 (C149.DRE44.FixedAnchorSupport.H xi)) := by
  classical
  unfold C149.DRE44.FixedAnchorSupport.H
  by_cases hb : angleMaximum (4/5) (1/5) (1/2) 1 2 xi≤(3/4:ℝ)*min xi 2
  · rw [max_eq_left hb]
    exact exists_product_profile_path xi hxi sigma0 sigma1 hkappa hK hnoise x hx
  · rw [max_eq_right (le_of_lt (lt_of_not_ge hb))]
    obtain ⟨z,hz,hmax⟩ := exists_angleMaximum (4/5:ℝ) (1/5) (1/2) 1 2 xi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at hz
    rw [←hmax]
    exact exists_fixedZ_profile_path z xi hz.1 hz.2 hxi sigma0 sigma1 hkappa hK hnoise x hx

/-- The literal scalar maximum vanishes at zero input, proved using its
compact angle maximizer rather than any physical profile identity. -/
theorem H_zero : C149.DRE44.FixedAnchorSupport.H 0=0 := by
  obtain ⟨z,hz,hmax⟩ := exists_angleMaximum (4/5:ℝ) (1/5) (1/2) 1 2 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hz0 : 0≤z := by norm_num at hz; linarith [hz.1]
  have hm : 0≤C149.OnePlaneScalar.mPlus (4/5) (1/5) z :=
    (mPlus_pos (4/5) (1/5) z (by norm_num at hz; linarith [hz.1])).le
  have hv : fixedZValue (4/5) (1/5) (1/2) 1 2 z 0=0 := by
    unfold fixedZValue
    norm_num only [one_mul,zero_sub,sub_zero]
    rw [min_eq_left hz0,max_eq_right (by linarith : -z≤0)]
    norm_num only [zero_mul,mul_zero,zero_add,add_zero]
    norm_num at hm ⊢
    exact hm
  unfold C149.DRE44.FixedAnchorSupport.H
  rw [←hmax,hv]
  norm_num

/-- At identically zero input, an identical comparison/reference family is
faithful eventually, has the exact fixed helper and zero actual noisy entropy.
This works for arbitrary preparations, with no additional noise premise. -/
theorem exists_faithful_zero_path
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ P : ℝ → PSDPair (Fin 2),
      (∀ᶠ T : ℝ in atTop, (P T).comparison.PosDef ∧ (P T).reference.PosDef ∧
        P T ∈ admissiblePairs (tau (4/5) (1/5)) .exact 0) ∧
      Tendsto (fun T => noisyOutputValue (sigma0 T) (sigma1 T) (P T)/T)
        atTop (𝓝 (C149.DRE44.FixedAnchorSupport.H 0)) := by
  obtain ⟨htau,htrace⟩ := tau_faithful (4/5:ℝ) (1/5)
    (by norm_num) (by norm_num) (by norm_num)
  let A (T : ℝ) := comparisonState (tau (4/5) (1/5)) (tau (4/5) (1/5)) T
  have hfaith : ∀ᶠ T : ℝ in atTop, FaithfulWithMarginal (A T) (tau (4/5) (1/5)) :=
    comparisonState_faithful_eventually htau htrace htau.posSemidef le_rfl
  have hAB : ∀ᶠ T : ℝ in atTop, FaithfulWithMarginal (A T) (tau (4/5) (1/5)) ∧
      FaithfulWithMarginal (A T) (tau (4/5) (1/5)) ∧ quantumRelEntropy (A T) (A T)=0 := by
    filter_upwards [hfaith] with T hT
    exact ⟨hT,hT,by simp [quantumRelEntropy,C003B.PositiveTrace.rTr]⟩
  obtain ⟨P,hP⟩ := exists_profile_path (tau (4/5) (1/5)) A A (fun _ => 0) hAB
  refine ⟨P,?_,?_⟩
  · filter_upwards [hP] with T hT
    exact ⟨hT.1,hT.2.1,hT.2.2.1⟩
  · rw [H_zero]
    apply Tendsto.congr' (f₁ := fun _ : ℝ => (0:ℝ)) _ tendsto_const_nhds
    filter_upwards [hP] with T hT
    rw [noisyOutputValue,hT.2.2.2.1,hT.2.2.2.2]
    simp [quantumRelEntropy,C003B.PositiveTrace.rTr]

/-- All nonnegative allocation ratios are realized along the common
proportional path xi*s(T), including exact zero for zero-weight allocations. -/
theorem exists_faithful_proportional_H_path (xi : ℝ) (hxi : 0 ≤ xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (s : ℝ → ℝ) (hs : Tendsto (fun T : ℝ => s T/T) atTop (𝓝 (1:ℝ))) :
    ∃ P : ℝ → PSDPair (Fin 2),
      (∀ᶠ T : ℝ in atTop, (P T).comparison.PosDef ∧ (P T).reference.PosDef ∧
        P T ∈ admissiblePairs (tau (4/5) (1/5)) .exact (xi*s T)) ∧
      Tendsto (fun T => noisyOutputValue (sigma0 T) (sigma1 T) (P T)/T)
        atTop (𝓝 (C149.DRE44.FixedAnchorSupport.H xi)) := by
  rcases hxi.eq_or_lt with hzero | hpos
  · have hxi0 : xi=0 := hzero.symm
    subst xi
    simpa only [zero_mul] using exists_faithful_zero_path sigma0 sigma1
  · apply exists_faithful_H_path xi hpos sigma0 sigma1 hkappa hK hnoise
    simpa only [mul_div_assoc,mul_one] using hs.const_mul xi

end C149.DRE44.QubitFaithfulHPath
