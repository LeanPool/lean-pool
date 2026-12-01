/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitSingletonUpper
public import LeanPool.C149.C149MovingRankRetainingUpper

/-!
Bounds for feasible complex qubit tuples through the physical rank alternatives.
-/

@[expose] public section


noncomputable section
open Matrix MeasureTheory Set
open scoped ComplexOrder MatrixOrder
namespace C149.GeneralQubitProfileUpper
open C003B.BlockGap C149.GeneralRateProfile C149.GeneralActiveRates
open C149.GeneralQubitFrameGeometry C149.GeneralQubitGenerators
open C149.DRE44.QubitFaithfulExactLower C149.DRE44.QubitPhysicalProfileLower
open C149.DRE43Completion C149.DRE43ThresholdSupport C149.DRE44OnePlane
open C149.GeneralQubitSingletonUpper C149.DRE44.OnePlaneNativeY
open C149.DRE44.MovingRankRetainingUpper

theorem physicalRateOutput_zero_left
    {H : Type*} [Fintype H] [DecidableEq H]
    (C0 C1 : Matrix H H ℂ) (c beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (hb : 0 ≤ beta)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ)
    (hzero : ∀ i, g0 i = 0) (hg1 : ∀ i, 0 ≤ g1 i) (hcap : ∀ i, g1 i ≤ beta) :
    physicalRateOutput C0 C1 c beta F0 F1 g0 g1=
      (1-c^2)*rTr (C1*rateMatrix F1 g1) := by
  rw [physicalRateOutput_eq_comparison_integral C0 C1 c beta hc hc1]
  calc
    _ = ∫ t in 0..beta, (1-c^2)*mass C1 (cutFrame F1 (rateCut g1 t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hb] at ht
      have hempty := rateCut_eq_empty g0 0 t (by intro i; rw [hzero i]) ht.1
      have : IsEmpty ↥(rateCut g0 t) := by rw [hempty]; infer_instance
      exact comparisonMass_empty_left C0 C1 c hc hc1 _ _
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,rate_input_integral g1 F1 C1 beta hg1 hcap]
      rfl

theorem one_label_output_le_product
    (p q c alpha beta xi : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ alpha) (hab : alpha ≤ beta)
    (C0 : Matrix (Fin 2) (Fin 2) ℂ)
    (F0 F1 : Matrix.unitaryGroup (Fin 2) ℂ) (g0 g1 : Fin 2 → ℝ)
    (hF : Feasible (tau p q) alpha beta xi C0 F0 F1 g0 g1)
    (hz : (∀ i, g0 i = 0) ∨ (∀ i, g1 i = 0)) :
    physicalRateOutput C0 (tau p q-C0) c beta F0 F1 g0 g1≤(1-c^2)*min xi beta := by
  have hb : 0≤ beta := ha.trans hab
  have ha' : 0≤1-c^2 := by nlinarith
  have htrace := (tau_faithful p q hp hq hpq).2
  have hcap0 := (rateMatrix_bounds F0 g0 beta hF.gamma0_nonneg hF.gamma0_cap).2
  have hcap1 := (rateMatrix_bounds F1 g1 beta hF.gamma1_nonneg
    (fun i => (hF.gamma1_cap i).trans hab)).2
  rcases hz with hz|hz
  · rw [physicalRateOutput_zero_left C0 _ c beta hc hc1 hb F0 F1 g0 g1
      hz hF.gamma1_nonneg (fun i => (hF.gamma1_cap i).trans hab)]
    have hbudget : rTr ((tau p q-C0)*rateMatrix F1 g1)≤ xi := by
      simpa [rateMatrix,hz,rTr] using hF.budget
    have hupper : rTr ((tau p q-C0)*rateMatrix F1 g1)≤ beta :=
      one_label_input_coefficient_le_cap (tau p q) (tau p q-C0) _ beta hb htrace
        hF.c1_pos.nonneg (by simpa using hF.c0_pos.nonneg) hcap1
    exact mul_le_mul_of_nonneg_left (le_min hbudget hupper) ha'
  · have hG1 : rateMatrix F1 g1=0 := by simp [rateMatrix,hz]
    rw [(physical_rate_output_one_label_of_rank_zero C0 _ c beta hc hc1 hb F0 F1 g0 g1
      hF.gamma0_nonneg hF.gamma0_cap hF.gamma1_nonneg (by rw [hG1]; simp)).2]
    have hbudget : rTr (C0*rateMatrix F0 g0)≤ xi := by
      simpa [hG1,rTr] using hF.budget
    have hupper : rTr (C0*rateMatrix F0 g0)≤ beta :=
      one_label_input_coefficient_le_cap (tau p q) C0 _ beta hb htrace
        hF.c0_pos.nonneg (Matrix.le_iff.mpr hF.c1_pos) hcap0
    exact mul_le_mul_of_nonneg_left (le_min hbudget hupper) ha'

theorem faithful_right_forces_zero (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (F0 F1 : Matrix.unitaryGroup (Fin 2) ℂ) (g0 g1 : Fin 2 → ℝ)
    (hg1 : ∀ i, 0 < g1 i) (hcompat : rateMatrix F0 g0 * tau p q * rateMatrix F1 g1 = 0) :
    ∀ i,g0 i=0 := by
  have htau := (tau_faithful p q hp hq hpq).1.isUnit
  have hprod : rateMatrix F0 g0*tau p q=0 :=
    (rateMatrix_isUnit_of_positive F1 g1 hg1).mul_right_cancel (by simpa using hcompat)
  exact (rateMatrix_zero_iff F0 g0).mp (htau.mul_right_cancel (by simpa using hprod))

/-- Literal source matrix optimization upper, for every feasible complex
tuple. Rank alternatives are resolved before any scalar supremum is taken. -/
theorem feasible_output_le_literalH
    (p q c alpha beta xi : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (C0 : Matrix (Fin 2) (Fin 2) ℂ)
    (F0 F1 : Matrix.unitaryGroup (Fin 2) ℂ) (g0 g1 : Fin 2 → ℝ)
    (hF : Feasible (tau p q) alpha beta xi C0 F0 F1 g0 g1) :
    physicalRateOutput C0 (tau p q-C0) c beta F0 F1 g0 g1≤
      max ((1-c^2)*min xi beta) (angleMaximum p q c alpha beta xi) := by
  have hproduct (hzero : (∀ i,g0 i=0) ∨ (∀ i,g1 i=0)) :
      physicalRateOutput C0 (tau p q-C0) c beta F0 F1 g0 g1≤
        max ((1-c^2)*min xi beta) (angleMaximum p q c alpha beta xi) :=
    (one_label_output_le_product p q c alpha beta xi hp hq hpq hc hc1 ha.le hab
      C0 F0 F1 g0 g1 hF hzero).trans (le_max_left _ _)
  rcases spectrum_cases g0 hF.gamma0_nonneg with hz0|hs0|hfull0
  · exact hproduct (Or.inl hz0)
  · rcases spectrum_cases g1 hF.gamma1_nonneg with hz1|hs1|hfull1
    · exact hproduct (Or.inr hz1)
    · obtain ⟨i,hi,hs0⟩ := hs0
      obtain ⟨j,hj,hs1⟩ := hs1
      obtain ⟨z,hzlo,hzhi,hout⟩ := singleton_output_le_fixedZ p q c alpha beta xi
        hp hq hpq hc hc1 ha hab C0 F0 F1 g0 g1 hF i j hi hj hs0 hs1
      have hcont := fixedZValue_continuousOn p q c alpha beta xi hp hq hc hc1
      have hinterval : (Set.Icc (4*p*q) 1).Nonempty := ⟨z,hzlo,hzhi⟩
      have hb := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
      exact hout.trans ((le_csSup hb ⟨z,⟨hzlo,hzhi⟩,rfl⟩).trans (le_max_right _ _))
    · exact hproduct (Or.inl (faithful_right_forces_zero p q hp hq hpq F0 F1 g0 g1
        hfull1 hF.compatible))
  · exact hproduct (Or.inr (faithful_left_forces_zero p q hp hq hpq F0 F1 g0 g1
      hfull0 hF.compatible))

theorem profile_le_literalH
    (p q c alpha beta xi : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta) (hxi : 0 ≤ xi) :
    profile (tau p q) c alpha beta xi≤
      max ((1-c^2)*min xi beta) (angleMaximum p q c alpha beta xi) := by
  apply csSup_le (rateValues_nonempty _ c alpha beta xi
    (tau_faithful p q hp hq hpq).1.posSemidef hc hc1 ha.le (ha.le.trans hab) hxi)
  rintro y ⟨C0,F0,F1,g0,g1,hF,rfl⟩
  exact feasible_output_le_literalH p q c alpha beta xi hp hq hpq hc hc1 ha hab
    C0 F0 F1 g0 g1 hF

end C149.GeneralQubitProfileUpper
