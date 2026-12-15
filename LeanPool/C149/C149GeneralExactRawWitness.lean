/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralRawPadding
public import LeanPool.C149.C149GeneralActiveRates
public import LeanPool.C149.C149GeneralRateOutputMonotone

/-! Starting with any actual maximizing compatible capped tuple, enlarge its
positive raw rates to attain the exact input budget. The original comparison
and positive frames are preserved. Actual inverse-dual projection monotonicity
and source feasibility force the same native output, without an assumed
optimizer identity or scalar concavification. -/

@[expose] public section


noncomputable section
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder BigOperators

namespace C149.GeneralRawPadding
open C003B.BlockGap C149.DRE43ThresholdSupport C149.GeneralRateProfile
open C149.DRE41.InputLog C149.DRE41.ExactInputCalibration
open C149.DRE41.FixedOutputUmegaki C149.GeneralActiveRates
open C149.GeneralRateOutputMonotone C149.GeneralProfileAttainment

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

omit [Nonempty H] in
/-- Monotonicity of nativeY for the same arbitrary complex partial frames,
derived from the actual inverse-dual range projections at every threshold. -/
theorem nativeY_mono_raw_rates_cutFrame
    (tau C0 : Matrix H H ℂ) (c alpha beta : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1) (hb : 0 ≤ beta)
    (hC0 : C0.PosSemidef) (hC1 : (tau - C0).PosSemidef)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (S0 S1 : Finset H)
    (gamma0 rho0 : S0 → ℝ) (gamma1 rho1 : S1 → ℝ)
    (h0 : ∀ i, gamma0 i ≤ rho0 i) (h1 : ∀ i, gamma1 i ≤ rho1 i) :
    nativeY tau C0 c (cutFrame F0 S0) (cutFrame F1 S1) gamma0 gamma1 alpha beta ≤
      nativeY tau C0 c (cutFrame F0 S0) (cutFrame F1 S1) rho0 rho1 alpha beta := by
  rw [nativeY_cutFrame tau C0 c alpha beta hc hc1,
    nativeY_cutFrame tau C0 c alpha beta hc hc1]
  apply physicalRateOutput_mono_rates C0 (tau-C0) c beta hc hc1 hb hC0 hC1 F0 F1
  · intro i
    simp only [extendRates]
    split_ifs with hi
    · exact min_le_min (h0 ⟨i,hi⟩) le_rfl
    · exact le_rfl
  · intro i
    simp only [extendRates]
    split_ifs with hi
    · exact min_le_min (h1 ⟨i,hi⟩) le_rfl
    · exact le_rfl

omit [Nonempty H] in
/-- Exact raw-input realization from an arbitrary maximizing capped
configuration. Its C0 and both active complex frames stay fixed; only a raw
positive rate is increased. The returned recapped tuple is source feasible
and maximality proves that its literal nativeY is unchanged. -/
theorem exists_exact_raw_rates_of_maximizer
    (tau C0 : Matrix H H ℂ) (htau : tau.PosSemidef) (ht : trace tau = 1)
    (c alpha beta xi : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (ha : 0 < alpha) (hab : alpha ≤ beta) (hx : 0 < xi)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (gamma0 gamma1 : H → ℝ)
    (hF : Feasible tau alpha beta xi C0 F0 F1 gamma0 gamma1)
    (hmax : physicalRateOutput C0 (tau - C0) c beta F0 F1 gamma0 gamma1 =
      profile tau c alpha beta xi) :
    ∃ (rho0 : rateCut gamma0 0 → ℝ) (rho1 : rateCut gamma1 0 → ℝ),
      (∀ i, 0<rho0 i) ∧ (∀ i, 0<rho1 i) ∧
      (∀ i, gamma0 i.val≤rho0 i) ∧ (∀ i, gamma1 i.val≤rho1 i) ∧
      rawInputCoefficient tau C0 (cutFrame F0 (rateCut gamma0 0))
        (cutFrame F1 (rateCut gamma1 0)) rho0 rho1=xi ∧
      nativeY tau C0 c (cutFrame F0 (rateCut gamma0 0))
        (cutFrame F1 (rateCut gamma1 0)) rho0 rho1 alpha beta =
          profile tau c alpha beta xi ∧
      Feasible tau alpha beta xi C0 F0 F1
        (extendRates (rateCut gamma0 0) (fun i => min (rho0 i) beta))
        (extendRates (rateCut gamma1 0) (fun i => min (rho1 i) alpha)) := by
  have hb : 0<beta := ha.trans_le hab
  have hraw := active_rawInputCoefficient tau C0 F0 F1 gamma0 gamma1
    hF.gamma0_nonneg hF.gamma1_nonneg
  have hYpos : 0<physicalRateOutput C0 (tau-C0) c beta F0 F1 gamma0 gamma1 := by
    rw [hmax]
    exact profile_pos tau htau ht c alpha beta xi hc hc1 ha.le hb hx
  have hYX := physicalRateOutput_le_input C0 (tau-C0) c beta hc hc1 hb.le
    hF.c0_pos hF.c1_pos F0 F1 gamma0 gamma1 hF.gamma0_nonneg hF.gamma1_nonneg
    hF.gamma0_cap (fun i => (hF.gamma1_cap i).trans hab)
  have hXpos : 0<rawInputCoefficient tau C0 (cutFrame F0 (rateCut gamma0 0))
      (cutFrame F1 (rateCut gamma1 0)) (fun i => gamma0 i.val) (fun i => gamma1 i.val) := by
    rw [hraw]
    exact hYpos.trans_le hYX
  have hXbudget : rawInputCoefficient tau C0 (cutFrame F0 (rateCut gamma0 0))
      (cutFrame F1 (rateCut gamma1 0)) (fun i => gamma0 i.val) (fun i => gamma1 i.val)≤xi := by
    rw [hraw]
    exact hF.budget
  obtain ⟨rho0,rho1,hr0,hr1,hg0,hg1,hexact⟩ := exists_exact_raw_rates tau C0
    hF.c0_pos hF.c1_pos (cutFrame F0 (rateCut gamma0 0))
    (cutFrame F1 (rateCut gamma1 0)) (fun i => gamma0 i.val) (fun i => gamma1 i.val)
    (positive_rates gamma0) (positive_rates gamma1) xi hXpos hXbudget
  have hcompat := active_compatible tau F0 F1 gamma0 gamma1 hF.compatible
  have hrecap := recapped_feasible tau C0 alpha beta xi ha.le hb.le hF.c0_pos hF.c1_pos
    F0 F1 (rateCut gamma0 0) (rateCut gamma1 0) rho0 rho1
    (fun i => (hr0 i).le) (fun i => (hr1 i).le) hcompat hexact.le
  refine ⟨rho0,rho1,hr0,hr1,hg0,hg1,hexact,?_,hrecap⟩
  have hupper := output_le_profile tau C0 c alpha beta xi hc hc1 hb.le F0 F1
    (extendRates (rateCut gamma0 0) (fun i => min (rho0 i) beta))
    (extendRates (rateCut gamma1 0) (fun i => min (rho1 i) alpha)) hrecap
  rw [← nativeY_cutFrame tau C0 c alpha beta hc hc1 F0 F1
    (rateCut gamma0 0) (rateCut gamma1 0) rho0 rho1] at hupper
  have hlower := nativeY_mono_raw_rates_cutFrame tau C0 c alpha beta hc hc1 hb.le
    hF.c0_pos hF.c1_pos F0 F1 (rateCut gamma0 0) (rateCut gamma1 0)
    (fun i => gamma0 i.val) rho0 (fun i => gamma1 i.val) rho1 hg0 hg1
  rw [active_nativeY tau C0 c alpha beta hc hc1 F0 F1 gamma0 gamma1
    hF.gamma0_nonneg hF.gamma1_nonneg hF.gamma0_cap hF.gamma1_cap,hmax] at hlower
  exact le_antisymm hupper hlower

/-- The arbitrary-maximizer padding theorem combined with compact attainment
supplies an exact raw physical witness of the full literal general profile. -/
theorem exists_exact_raw_profile_witness
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (ht : trace tau = 1)
    (c alpha beta xi : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (ha : 0 < alpha) (hab : alpha ≤ beta) (hx : 0 < xi) :
    ∃ (S0 S1 : Finset H) (C0 : Matrix H H ℂ)
      (U0 : Matrix H S0 ℂ) (U1 : Matrix H S1 ℂ)
      (rho0 : S0 → ℝ) (rho1 : S1 → ℝ),
      C0.PosSemidef ∧ (tau-C0).PosSemidef ∧
      U0ᴴ*U0=1 ∧ U1ᴴ*U1=1 ∧ U0ᴴ*tau*U1=0 ∧
      (∀ i, 0<rho0 i) ∧ (∀ i, 0<rho1 i) ∧
      rawInputCoefficient tau C0 U0 U1 rho0 rho1=xi ∧
      nativeY tau C0 c U0 U1 rho0 rho1 alpha beta=profile tau c alpha beta xi := by
  obtain ⟨C0,F0,F1,gamma0,gamma1,hF,hmax⟩ := exists_profile_maximizer tau
    c alpha beta xi htau.posSemidef hc.le hc1 ha.le hab hx.le
  obtain ⟨rho0,rho1,hr0,hr1,_,_,hexact,hY,_⟩ := exists_exact_raw_rates_of_maximizer
    tau C0 htau.posSemidef ht c alpha beta xi hc.le hc1 ha hab hx F0 F1 gamma0 gamma1 hF hmax.symm
  exact ⟨rateCut gamma0 0,rateCut gamma1 0,C0,cutFrame F0 (rateCut gamma0 0),
    cutFrame F1 (rateCut gamma1 0),rho0,rho1,hF.c0_pos,hF.c1_pos,
    cutFrame_isometry F0 _,cutFrame_isometry F1 _,
    active_compatible tau F0 F1 gamma0 gamma1 hF.compatible,hr0,hr1,hexact,hY⟩

end C149.GeneralRawPadding
