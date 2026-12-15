/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralSharpSaturation
public import LeanPool.C149.C149GeneralRawPadding

/-!
Rate profiles for compatible commuting generators, with the product path giving the
benchmark.
-/

@[expose] public section


noncomputable section
open Matrix MeasureTheory Set
open scoped ComplexOrder MatrixOrder BigOperators
namespace C149.CommutingRateBenchmark
open C003B.BlockGap C149.GeneralRateProfile C149.DRE43ThresholdSupport
open C149.DRE43Completion C149.GeneralRawPadding C149.GeneralSaturation
variable {H : Type*} [Fintype H] [DecidableEq H]

omit [DecidableEq H] in
/-- A faithful helper removes the weight from compatible commuting generators.
Only the first generator's commutator is needed for this implication. -/
theorem ordinary_compatible_of_commute (tau G0 G1 : Matrix H H ℂ)
    (htau : tau.PosDef) (hcomm : Commute G0 tau) (h : G0 * tau * G1 = 0) :
    G0*G1=0 := by
  classical
  apply htau.isUnit.mul_left_cancel
  simpa only [←Matrix.mul_assoc,hcomm.eq,h,Matrix.mul_zero] using h

omit [DecidableEq H] in
/-- At ordinary orthogonal cuts the actual inverse-dual Gram is scalar, so
its native comparison mass is precisely a times the actual two input masses. -/
theorem comparisonMass_orthogonal
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (C0 C1 : Matrix H H ℂ) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (U : Matrix H I ℂ) (V : Matrix H J ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hcross : Uᴴ * V = 0) :
    comparisonMass C0 C1 c U V=(1-c^2)*(mass C0 U+mass C1 V) := by
  rw [comparisonMass_core C0 C1 c hc hc1 U V hU hV,hcross]
  have hcore : C149.DualGram.core c (0 : Matrix I J ℂ)=1 := by
    ext i j
    cases i <;> cases j <;> simp [C149.DualGram.core,Matrix.one_apply]
  rw [hcore,inv_one,Matrix.mul_one,comparisonWeight_trace]

/-- The genuine spectral integral equals aX for commuting compatible rates.
The comparison blocks need not commute for this identity. -/
theorem physicalRateOutput_eq_a_input
    (tau C0 : Matrix H H ℂ) (htau : tau.PosDef)
    (c beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (hb : 0 ≤ beta)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ)
    (hg0 : ∀ i, 0 ≤ g0 i) (hg1 : ∀ i, 0 ≤ g1 i)
    (hcap0 : ∀ i, g0 i ≤ beta) (hcap1 : ∀ i, g1 i ≤ beta)
    (hcomm : Commute (rateMatrix F0 g0) tau)
    (hcomp : rateMatrix F0 g0 * tau * rateMatrix F1 g1 = 0) :
    physicalRateOutput C0 (tau-C0) c beta F0 F1 g0 g1=
      (1-c^2)*(rTr (C0*rateMatrix F0 g0)+rTr ((tau-C0)*rateMatrix F1 g1)) := by
  have hord := ordinary_compatible_of_commute tau _ _ htau hcomm hcomp
  have hord' : rateMatrix F0 g0*(1 : Matrix H H ℂ)*rateMatrix F1 g1=0 := by
    simpa only [Matrix.mul_one] using hord
  rw [physicalRateOutput_eq_comparison_integral C0 (tau-C0) c beta hc hc1]
  have h0 := finite_cut_integrable g0 g1
    (fun S => mass C0 (cutFrame F0 S.1)) 0 beta
  have h1 := finite_cut_integrable g0 g1
    (fun S => mass (tau-C0) (cutFrame F1 S.2)) 0 beta
  calc
    _ = ∫ t in (0:ℝ)..beta, (1-c^2)*
      (mass C0 (cutFrame F0 (rateCut g0 t))+mass (tau-C0) (cutFrame F1 (rateCut g1 t))) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht0 : 0≤t := by simpa only [min_eq_left hb] using ht.1
      have hx := rate_cross_zero F0 F1 g0 g1 (1 : Matrix H H ℂ) hord' t t ht0 ht0
      apply comparisonMass_orthogonal C0 (tau-C0) c hc hc1 _ _
        (cutFrame_isometry F0 _) (cutFrame_isometry F1 _)
      simpa only [Matrix.mul_one] using hx
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add h0 h1,
        rate_input_integral g0 F0 C0 beta hg0 hcap0,
        rate_input_integral g1 F1 (tau-C0) beta hg1 hcap1]
      rfl

/-- Literal source-rate sector; all comparison and generator blocks commute
with the helper. The source spectral objective itself is retained. -/
def rateValues (tau : Matrix H H ℂ) (c alpha beta xi : ℝ) : Set ℝ :=
  {y | ∃ (C0 : Matrix H H ℂ) (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ),
    Feasible tau alpha beta xi C0 F0 F1 g0 g1 ∧ Commute C0 tau ∧
    Commute (rateMatrix F0 g0) tau ∧ Commute (rateMatrix F1 g1) tau ∧
    y=physicalRateOutput C0 (tau-C0) c beta F0 F1 g0 g1}

/-- The supremum of native spectral-integral outputs over feasible comparison blocks and
generators that commute with the helper. -/
def profile (tau : Matrix H H ℂ) (c alpha beta xi : ℝ) : ℝ :=
  sSup (rateValues tau c alpha beta xi)

theorem product_mem_rateValues (tau : Matrix H H ℂ)
    (htau : tau.PosSemidef) (ht : trace tau = 1)
    (c alpha beta xi : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (ha : 0 ≤ alpha) (hb : 0 ≤ beta) (hx : 0 ≤ xi) :
    (1-c^2)*min xi beta ∈ rateValues tau c alpha beta xi := by
  let g := min xi beta
  have hg : 0≤g := le_min hx hb
  have hcost : rTr (tau*rateMatrix (1 : Matrix.unitaryGroup H ℂ) (fun _ => g))=g := by
    rw [rateMatrix_one_const]
    simp [rTr, ht]
  have hF : Feasible tau alpha beta xi tau 1 1 (fun _ => g) (fun _ => 0) := by
    constructor
    · exact htau
    · simpa using (Matrix.PosSemidef.zero : (0 : Matrix H H ℂ).PosSemidef)
    · exact fun _ => hg
    · exact fun _ => le_rfl
    · exact fun _ => min_le_right xi beta
    · exact fun _ => ha
    · simp [rateMatrix_one_const]
    · simpa only [sub_self,Matrix.zero_mul,show rTr (0 : Matrix H H ℂ)=0 by simp
      [rTr],add_zero] using
        hcost.le.trans (min_le_left xi beta)
  refine ⟨tau,1,1,(fun _ => g),(fun _ => 0),hF,Commute.refl tau,?_,?_,?_⟩
  · simp only [rateMatrix_one_const]; exact (Commute.one_left tau).smul_left g
  · simp only [rateMatrix_one_const,zero_smul]; exact Commute.zero_left tau
  · have hout := C149.DRE44.MovingRankRetainingUpper.physical_rate_output_one_label_of_rank_zero
      tau (tau-tau) c beta hc hc1 hb 1 1 (fun _ => g) (fun _ => 0)
      (fun _ => hg) (fun _ => min_le_right xi beta) (fun _ => le_rfl)
      (by simp [rateMatrix])
    rw [hout.2]
    change (1-c^2)*g=(1-c^2)*rTr (tau*rateMatrix (1 : Matrix.unitaryGroup H ℂ) (fun _ => g))
    rw [hcost]

theorem rateValues_bddAbove (tau : Matrix H H ℂ) (c alpha beta xi : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1) (hb : 0 ≤ beta) :
    BddAbove (rateValues tau c alpha beta xi) := by
  apply (C149.GeneralRateProfile.rateValues_bddAbove tau c alpha beta xi hc hc1 hb).mono
  rintro y ⟨C0,F0,F1,g0,g1,hF,_,_,_,rfl⟩
  exact ⟨C0,F0,F1,g0,g1,hF,rfl⟩

/-- Sharp source commuting benchmark for every faithful trace-one finite
helper. This theorem includes, rather than assumes, product attainment. -/
theorem profile_eq_product (tau : Matrix H H ℂ) (htau : tau.PosDef) (ht : trace tau = 1)
    (c alpha beta xi : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (ha : 0 ≤ alpha) (hab : alpha ≤ beta) (hx : 0 ≤ xi) :
    profile tau c alpha beta xi=(1-c^2)*min xi beta := by
  have hb := ha.trans hab
  have hm := product_mem_rateValues tau htau.posSemidef ht c alpha beta xi hc hc1 ha hb hx
  apply le_antisymm
  · apply csSup_le ⟨_,hm⟩
    rintro y ⟨C0,F0,F1,g0,g1,hF,hC,hG0,hG1,rfl⟩
    have ha0 : 0≤1-c^2 := by nlinarith
    have hinput := physicalRateOutput_eq_a_input tau C0 htau c beta hc hc1 hb
      F0 F1 g0 g1 hF.gamma0_nonneg hF.gamma1_nonneg hF.gamma0_cap
      (fun i => (hF.gamma1_cap i).trans hab) hG0 hF.compatible
    have hbudget : physicalRateOutput C0 (tau-C0) c beta F0 F1 g0 g1≤(1-c^2)*xi := by
      rw [hinput]; exact mul_le_mul_of_nonneg_left hF.budget ha0
    have hcap := physicalRateOutput_le_sharp_cap_trace_one tau C0 htau
      (by simp [rTr,ht]) hF.c0_pos hF.c1_pos c beta hc hc1 hb F0 F1 g0 g1 hF.compatible
    rw [mul_min_of_nonneg _ _ ha0]
    exact le_min hbudget hcap
  · exact le_csSup (rateValues_bddAbove tau c alpha beta xi hc hc1 hb) hm

end C149.CommutingRateBenchmark
