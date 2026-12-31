/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.SmoothFloor
public import LeanPool.BeurlingHelson.FourierAdaptiveCompression

/-! # Residuals for regularized self-charge -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierSmoothSelfCharge
open MeasureTheory FourierSmoothFloor FourierRootCovariance FourierMeasureSelfCharge
open WeakMeasureSelection FourierActualHierarchy FourierAdaptiveCompression
open scoped BigOperators

/-- The absolute difference between the product of the `t`-th powers of regularized `a`, `b` and
that of `c`. -/
def smoothFloorError (δ a b c t : ℝ) : ℝ :=
  |regularize δ a ^ t * regularize δ b ^ t - regularize δ c ^ t|

/-- The supremum of `smoothFloorError δ a b c t` over `t` in `[0,1]`. -/
def smoothResidual (δ a b c : ℝ) : ℝ :=
  sSup ((fun t=>smoothFloorError δ a b c t) '' Set.Icc (0:ℝ) 1)

theorem smoothFloorError_bounds (δ a b c t : ℝ)
    (hδ : 0 < δ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (ht : 0 ≤ t) :
    0≤smoothFloorError δ a b c t ∧ smoothFloorError δ a b c t≤1 := by
  have hA0 := (reg_pos δ a hδ ha).le
  have hB0 := (reg_pos δ b hδ hb).le
  have hC0 := (reg_pos δ c hδ hc).le
  have hA : 0≤regularize δ a ^ t:=Real.rpow_nonneg hA0 _
  have hB : 0≤regularize δ b ^ t:=Real.rpow_nonneg hB0 _
  have hC : 0≤regularize δ c ^ t:=Real.rpow_nonneg hC0 _
  have hA1 := Real.rpow_le_one hA0 (reg_le_one δ a hδ ha1) ht
  have hB1 := Real.rpow_le_one hB0 (reg_le_one δ b hδ hb1) ht
  have hC1 := Real.rpow_le_one hC0 (reg_le_one δ c hδ hc1) ht
  unfold smoothFloorError
  refine ⟨abs_nonneg _,abs_le.mpr ⟨?_,?_⟩⟩
  · nlinarith [mul_nonneg hA hB]
  · nlinarith [mul_le_mul_of_nonneg_right hA1 hB]

theorem smoothResidual_bounds (δ a b c : ℝ)
    (hδ : 0 < δ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    0≤smoothResidual δ a b c ∧ smoothResidual δ a b c≤1 := by
  unfold smoothResidual
  have hall (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1):=smoothFloorError_bounds δ a b c t hδ ha ha1 hb hb1
      hc hc1 ht.1
  have hba : BddAbove ((fun t=>smoothFloorError δ a b c t) '' Set.Icc (0:ℝ) 1) := by
    use 1
    rintro _ ⟨t,ht,rfl⟩
    exact (hall t ht).2
  have h0 : (0:ℝ)∈Set.Icc (0:ℝ) 1:=by norm_num
  constructor
  · exact (hall 0 h0).1.trans (le_csSup hba ⟨0,h0,rfl⟩)
  · have hn : (((fun t=>smoothFloorError δ a b c t) '' Set.Icc (0:ℝ) 1):Set ℝ).Nonempty :=
      ⟨smoothFloorError δ a b c 0,⟨0,h0,rfl⟩⟩
    apply csSup_le hn
    rintro v ⟨t,ht,rfl⟩
    exact (hall t ht).2

theorem smoothResidual_weighted (δ a b c : ℝ)
    (hδ : 0 < δ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    Real.sqrt (a*b)*smoothResidual δ a b c≤2*Real.sqrt δ+2*|Real.sqrt (a*b)-Real.sqrt c| := by
  by_cases hs : Real.sqrt (a*b)=0
  · rw [hs,zero_mul]
    positivity
  · have hp : 0<Real.sqrt (a*b):=lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs)
    rw [mul_comm]
    apply (le_div_iff₀ hp).mp
    unfold smoothResidual
    have hn : (((fun t=>smoothFloorError δ a b c t) '' Set.Icc (0:ℝ) 1):Set ℝ).Nonempty :=
      ⟨smoothFloorError δ a b c 0,⟨0,by norm_num,rfl⟩⟩
    apply csSup_le hn
    rintro v ⟨t,ht,rfl⟩
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    exact smooth_self_residual δ a b c t hδ ha ha1 hb hb1 hc hc1 ht.1 ht.2

theorem smoothResidual_continuous {Y : Type*} [TopologicalSpace Y]
    (δ : ℝ) (a b c : Y → ℝ) (hδ : 0 < δ)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x) (hc0 : ∀ x, 0 ≤ c x) :
    Continuous (fun x=>smoothResidual δ (a x) (b x) (c x)) := by
  unfold smoothResidual
  apply isCompact_Icc.continuous_sSup
  have hA : Continuous (fun x : Y×ℝ=>regularize δ (a x.1)):=
    ((ha.comp continuous_fst).add continuous_const).div_const _
  have hB : Continuous (fun x : Y×ℝ=>regularize δ (b x.1)):=
    ((hb.comp continuous_fst).add continuous_const).div_const _
  have hC : Continuous (fun x : Y×ℝ=>regularize δ (c x.1)):=
    ((hc.comp continuous_fst).add continuous_const).div_const _
  have haP := hA.rpow continuous_snd (fun x=>Or.inl (reg_pos δ (a x.1) hδ (ha0 x.1)).ne')
  have hbP := hB.rpow continuous_snd (fun x=>Or.inl (reg_pos δ (b x.1) hδ (hb0 x.1)).ne')
  have hcP := hC.rpow continuous_snd (fun x=>Or.inl (reg_pos δ (c x.1) hδ (hc0 x.1)).ne')
  exact ((haP.mul hbP).sub hcP).abs

theorem actual_smooth_root_charge (ν : Measure ℝ) [IsFiniteMeasure ν]
    (w : ℝ → ℝ) (δ M E : ℝ)
    (hν : ν.real Set.univ ≤ M) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hwm : Continuous w) (hw : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (hδ : 0 < δ) (hErr : rootErrorEnergy ν w ≤ E ^ 2) :
    rootNovelty ν (fun xy=>smoothResidual δ (w xy.1) (w xy.2) (w (xy.1-xy.2)))
      (fun x=>Real.sqrt (w x))≤2*M^2*Real.sqrt δ+2*M*E := by
  let a : ℝ×ℝ→ℝ:=fun xy=>w xy.1
  let b : ℝ×ℝ→ℝ:=fun xy=>w xy.2
  let c : ℝ×ℝ→ℝ:=fun xy=>w (xy.1-xy.2)
  let R : ℝ×ℝ→ℝ:=fun xy=>smoothResidual δ (a xy) (b xy) (c xy)
  let K : ℝ×ℝ→ℝ:=fun xy=>|Real.sqrt (a xy*b xy)-Real.sqrt (c xy)|
  have ha (xy : ℝ×ℝ):0≤a xy:=hw _
  have hb (xy : ℝ×ℝ):0≤b xy:=hw _
  have hc (xy : ℝ×ℝ):0≤c xy:=hw _
  have ha1 (xy : ℝ×ℝ):a xy≤1:=hw1 _
  have hb1 (xy : ℝ×ℝ):b xy≤1:=hw1 _
  have hc1 (xy : ℝ×ℝ):c xy≤1:=hw1 _
  have haM : Continuous a:=hwm.comp continuous_fst
  have hbM : Continuous b:=hwm.comp continuous_snd
  have hcM : Continuous c:=hwm.comp (continuous_fst.sub continuous_snd)
  have hRM : Continuous R:=smoothResidual_continuous δ a b c hδ haM hbM hcM ha hb hc
  have hMass : (ν.prod ν).real Set.univ≤M^2:=pairMass_bound ν M hν
  have hAb (xy : ℝ×ℝ):Real.sqrt (a xy*b xy)≤1:=by
    have h:a xy*b xy≤1:=by simpa using mul_le_mul (ha1 xy) (hb1 xy) (hb xy) (by norm_num : (0:ℝ)≤1)
    simpa using Real.sqrt_le_sqrt h
  have hKm : Measurable K:=continuous_abs.measurable.comp
    ((Real.continuous_sqrt.measurable.comp (haM.measurable.mul hbM.measurable)).sub
      (Real.continuous_sqrt.measurable.comp hcM.measurable))
  have hKb (xy : ℝ×ℝ):K xy≤1:=by
    unfold K
    have h : Real.sqrt (c xy)≤1:=by simpa using Real.sqrt_le_sqrt (hc1 xy)
    exact abs_le.mpr
        ⟨by linarith [Real.sqrt_nonneg (a xy*b xy)],by linarith [hAb xy,Real.sqrt_nonneg (c xy)]⟩
  have hErr' : (∫ xy,K xy^2 ∂ν.prod ν)≤E^2:=by
    unfold K
    simp_rw [abs_sub_comm (Real.sqrt (a _*b _)) _,sq_abs]
    exact hErr
  have hKI : Integrable K (ν.prod ν):=(integrable_const (1:ℝ)).mono' hKm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun xy=>by
      change ‖K xy‖≤1
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact hKb xy))
  have hCS := integral_square_CS (ν.prod ν) K 1 hKm (fun _=>abs_nonneg _) hKb
  have hL20 : 0≤∫ xy,K xy^2 ∂ν.prod ν:=integral_nonneg (fun _=>sq_nonneg _)
  have hL10 : 0≤∫ xy,K xy ∂ν.prod ν:=integral_nonneg (fun _=>abs_nonneg _)
  have hL1 : (∫ xy,K xy ∂ν.prod ν)≤M*E:=by
    apply (sq_le_sq₀ hL10 (mul_nonneg hM hE)).mp
    rw [mul_pow]
    exact hCS.trans (mul_le_mul hMass hErr' hL20 (sq_nonneg M))
  have hLeft : Integrable (fun xy=>R xy*Real.sqrt (a xy*b xy)) (ν.prod ν):=by
    apply (integrable_const (1:ℝ)).mono' (hRM.measurable.mul
      (Real.continuous_sqrt.measurable.comp
          (haM.measurable.mul hbM.measurable))).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun xy=>by
      change ‖R xy*Real.sqrt (a xy*b xy)‖≤1
      have hr:=smoothResidual_bounds δ (a xy) (b xy) (c xy) hδ (ha xy) (ha1 xy) (hb xy) (hb1 xy)
          (hc xy) (hc1 xy)
      rw [Real.norm_of_nonneg (mul_nonneg hr.1 (Real.sqrt_nonneg _))]
      simpa using mul_le_mul hr.2 (hAb xy) (Real.sqrt_nonneg _) (by norm_num : (0:ℝ)≤1))
  have hpt (xy : ℝ×ℝ):R xy*Real.sqrt (a xy*b xy)≤2*Real.sqrt δ+2*K xy:=by
    rw [mul_comm]
    exact smoothResidual_weighted δ (a xy) (b xy) (c xy) hδ (ha xy) (ha1 xy) (hb xy) (hb1 xy)
        (hc xy) (hc1 xy)
  change (∫ xy : ℝ×ℝ,R xy*Real.sqrt (a xy)*Real.sqrt (b xy) ∂ν.prod ν)≤_
  calc
    _ = ∫ xy,R xy*Real.sqrt (a xy*b xy) ∂ν.prod ν:=by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun xy=>by
        change R xy*Real.sqrt (a xy)*Real.sqrt (b xy)=R xy*Real.sqrt (a xy*b xy)
        rw [Real.sqrt_mul (ha xy)];ring)
    _ ≤ ∫ xy,2*Real.sqrt δ+2*K xy ∂ν.prod ν:=integral_mono hLeft
        ((integrable_const _).add (hKI.const_mul (2:ℝ))) hpt
    _ = (ν.prod ν).real Set.univ*(2*Real.sqrt δ)+2*(∫ xy,K xy ∂ν.prod ν):=by
      rw [integral_add (integrable_const _)
          (hKI.const_mul _),integral_const,smul_eq_mul,integral_const_mul]
    _ ≤ _:=by linarith [mul_le_mul_of_nonneg_right hMass (by positivity : (0:ℝ)≤2*Real.sqrt δ),hL1]

section M8
open FourierActualM10 AdaptivePromotion FourierMeasureTransfer WeakMeasureCore
    StrongEntropySelector RelativeSelector RelativeMeasureEntropy
variable {τ ι : Type*} [Fintype τ] [Fintype ι]

/-- The smoothing scale `1 / (10^12 M^4)`. -/
def m8delta (M : ℝ) : ℝ:=1/(10^12*M^4)

theorem adaptive_smooth_mask_invariant (ν : Measure ℝ) [IsFiniteMeasure ν]
    (p : τ → ℝ) (q : τ → ι → ℝ) (s : τ → ι → ℝ) (M c S : ℝ)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M) (hc : 0 ≤ c) (hc1 : c ≤ 1 / 10 ^ 6)
    (hS : 0 ≤ S) (hS1 : S ≤ M)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hq : ∀ t i, 0 ≤ q t i) (hq1 : ∀ t, ∑ i, q t i = 1)
    (hStrong : ∀ t, strongWeak ν (q t) (fun i => χ (s t i)) M ((c / M) ^ 2))
    (hRel : relWeakComplex ν p (fun t x => ‖witnessMean (q t) (s t) x‖ ^ 2) M
        ((c ^ 2 / M ^ 3) * S)) :
    let W:=primitiveMask p q s
    let R:=fun xy : ℝ×ℝ=>smoothResidual (m8delta M) (W xy.1) (W xy.2) (W (xy.1-xy.2))
    Continuous W ∧ (∀ x,0≤W x ∧ W x≤1) ∧ W 0=1 ∧
    (∀ x,witnessMean (flatWeights p q) (flatShifts s) x=(W x:ℂ)) ∧
    strongWeak ν (flatWeights p q) (fun st=>χ (flatShifts s st)) M (3*c^2/M^2) ∧
    mweak ν (flatWeights p q) (fun st=>χ (flatShifts s st)) (3*c^2/M^2) ∧
    Continuous R ∧ (∀ xy,0≤R xy ∧ R xy≤1) ∧
    rootNovelty ν R (fun x=>Real.sqrt (W x))<1/10000 := by
  let W:=primitiveMask p q s
  let R:=fun xy : ℝ×ℝ=>smoothResidual (m8delta M) (W xy.1) (W xy.2) (W (xy.1-xy.2))
  have hm : 0<M:=by linarith
  have hδ : 0<m8delta M:=by unfold m8delta;positivity
  obtain ⟨hStrong',hWeak,hRoot⟩:=adaptive_raw_root_invariant ν p q s M c S hm hν hc hS hS1 hp hp1
      hq hq1 hStrong hRel
  have hW : Continuous W:=primitive_mask_continuous p q s
  have hB (x : ℝ):0≤W x ∧ W x≤1:=primitive_mask_bounds p q s hp hp1 hq hq1 x
  have hR : Continuous R:=smoothResidual_continuous (m8delta M) (fun xy : ℝ×ℝ=>W xy.1)
    (fun xy : ℝ×ℝ=>W xy.2) (fun xy : ℝ×ℝ=>W (xy.1-xy.2)) hδ
    (hW.comp continuous_fst) (hW.comp continuous_snd) (hW.comp (continuous_fst.sub continuous_snd))
    (fun xy=>(hB xy.1).1) (fun xy=>(hB xy.2).1) (fun xy=>(hB _).1)
  have hRb (xy : ℝ×ℝ):0≤R xy ∧ R xy≤1:=smoothResidual_bounds (m8delta M) _ _ _ hδ
    (hB _).1 (hB _).2 (hB _).1 (hB _).2 (hB _).1 (hB _).2
  have hSelf:=actual_smooth_root_charge ν W (m8delta M) M (3*c/M) hν hm.le (by positivity) hW
    (fun x=>(hB x).1) (fun x=>(hB x).2) hδ hRoot
  have hc1' : c≤1/1000000:=by norm_num at hc1 ⊢;exact hc1
  have hth : 2*M^2*Real.sqrt (m8delta M)+2*M*(3*c/M)<1/10000:=by
    rw [show m8delta M=(1:ℝ)/(1000000000000*M^4) by unfold m8delta;norm_num]
    exact smooth_adaptive_self_threshold M c (3*c/M) hM hc hc1' le_rfl
  exact ⟨hW,hB,primitive_mask_zero p q s hp1 hq1,primitive_mask_mean p q
      s,hStrong',hWeak,hR,hRb,hSelf.trans_lt hth⟩

end M8
end FourierSmoothSelfCharge

end
end FourierBank
