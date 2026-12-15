/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149NativeSumTransport
public import LeanPool.C149.C149GeneralQubitProfileLower

/-! The three actual normalized source-plane witnesses, retaining G1 rank. -/

@[expose] public section


noncomputable section
open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder BigOperators
namespace C149.RankSharpPlanes
open C003B.BlockGap C149.DRE43ThresholdSupport C149.GeneralRateProfile
open C149.NativeBlockSum C149.NativeSumTransport C149.GeneralRawPadding
open C149.DRE41.InputLog C149.DRE41.ExactInputCalibration C149.GeneralActiveRates
open C149.DRE41.CappedSpectrum C149.DRE41.FixedOutputUmegaki C149.DRE41.SortedOutputLog
open C149.DRE44.OnePlaneNativeY C149.DRE44.QubitFaithfulExactLower C149.DRE44OnePlane
open C149.OnePlaneScalar C149.ScalarSupportMax

variable {H J : Type*} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]

omit [Fintype H] [DecidableEq H] in
theorem rawExponent_const (U : Matrix H J ℂ) (r : ℝ) :
    rawExponent U (fun _ => r)=r • (U*Uᴴ) := by
  have hd : diagonal (fun _ : J => (r : ℂ))=r • (1 : Matrix J J ℂ) := by
    ext a b
    by_cases hab : a=b <;> simp [hab]
  rw [rawExponent,hd,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]

omit [DecidableEq H] in
theorem frame_projector_rank (U : Matrix H J ℂ) (hU : Uᴴ * U = 1) :
    (U*Uᴴ).rank=Fintype.card J := by
  have he : U*Uᴴ*U=U := by rw [Matrix.mul_assoc,hU,Matrix.mul_one]
  have hr := C149.HelperPlaneWhitening.frame_rank U hU
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left U Uᴴ).trans hr.le
  · have hi := Matrix.rank_mul_le_left (U*Uᴴ) U
    rw [he,hr] at hi
    exact hi

omit [DecidableEq H] in
theorem rawExponent_const_rank (U : Matrix H J ℂ) (hU : Uᴴ * U = 1) (r : ℝ) (hr : r ≠ 0) :
    (rawExponent U (fun _ => r)).rank=Fintype.card J := by
  rw [rawExponent_const]
  change (((r : ℂ) • (U*Uᴴ))).rank=Fintype.card J
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hr : (r : ℂ)≠0))]
  exact frame_projector_rank U hU

theorem physicalRateOutput_zero_label0 (C0 C1 : Matrix H H ℂ)
    (c beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (hb : 0 ≤ beta)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g1 : H → ℝ)
    (hg1 : ∀ i, 0 ≤ g1 i) (hcap : ∀ i, g1 i ≤ beta) :
    physicalRateOutput C0 C1 c beta F0 F1 (fun _ => 0) g1=
      (1-c^2)*rTr (C1*rateMatrix F1 g1) := by
  rw [physicalRateOutput_eq_comparison_integral C0 C1 c beta hc hc1]
  calc
    _ = ∫ t in 0..beta, (1-c^2)*C149.DRE43Completion.mass C1 (cutFrame F1 (rateCut g1 t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hb] at ht
      have he := rateCut_eq_empty (fun _ : H => (0 : ℝ)) 0 t (fun _ => le_rfl) ht.1
      have : IsEmpty ↥(rateCut (fun _ : H => (0 : ℝ)) t) := by rw [he]; infer_instance
      exact comparisonMass_empty_left _ _ c hc hc1 _ _
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,rate_input_integral g1 F1 C1 beta hg1 hcap]
      rfl

/-- A two-dimensional feasible source tuple realizing the specified input and output with a
prescribed rank for the label-one generator. -/
structure PlaneWitness (p q c alpha beta x y : ℝ) (rank1 : ℕ) where
  /-- The label-zero comparison block, with `tau p q - C` supplying label one. -/
  C : Matrix (Fin 2) (Fin 2) ℂ
  /-- The unitary frame for the label-zero generator on `Fin 2`. -/
  E0 : Matrix.unitaryGroup (Fin 2) ℂ
  /-- The unitary frame for the label-one generator on `Fin 2`. -/
  E1 : Matrix.unitaryGroup (Fin 2) ℂ
  /-- The real rates of the label-zero generator in frame `E0`. -/
  g0 : Fin 2 → ℝ
  /-- The real rates of the label-one generator in frame `E1`. -/
  g1 : Fin 2 → ℝ
  feasible : Feasible (tau p q) alpha beta x C E0 E1 g0 g1
  input_eq : rTr (C*rateMatrix E0 g0)+rTr ((tau p q-C)*rateMatrix E1 g1)=x
  output_eq : physicalRateOutput C (tau p q-C) c beta E0 E1 g0 g1=y
  rank_eq : (rateMatrix E1 g1).rank=rank1

theorem exists_zero_plane (p q c alpha beta : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ alpha) (hb : 0 ≤ beta) :
    Nonempty (PlaneWitness p q c alpha beta beta ((1-c^2)*beta) 0) := by
  have htau := (tau_faithful p q hp hq hpq).1.posSemidef
  have ht := (tau_faithful p q hp hq hpq).2
  have hcost : rTr (tau p q*rateMatrix (1 : Matrix.unitaryGroup (Fin 2) ℂ)
    (fun _ => beta))=beta := by
    rw [rateMatrix_one_const]
    simp [rTr, ht]
  have hzero : rateMatrix (1 : Matrix.unitaryGroup (Fin 2) ℂ) (fun _ => (0 : ℝ))=0 := by
    simp [rateMatrix_one_const]
  refine ⟨⟨tau p q,1,1,(fun _ => beta),(fun _ => 0),?_,?_,?_,?_⟩⟩
  · refine ⟨htau,by simpa using (Matrix.PosSemidef.zero : (0 : Matrix (Fin 2) (Fin 2)
    ℂ).PosSemidef),
      (fun _ => hb),(fun _ => le_rfl),(fun _ => le_rfl),(fun _ => ha),by simp [hzero],?_⟩
    simpa only [sub_self,Matrix.zero_mul,show rTr (0 : Matrix (Fin 2) (Fin 2) ℂ)=0 by simp
      [rTr],add_zero] using hcost.le
  · simpa only [sub_self,Matrix.zero_mul,show rTr (0 : Matrix (Fin 2) (Fin 2) ℂ)=0 by simp
    [rTr],add_zero] using hcost
  · have hy := (C149.DRE44.MovingRankRetainingUpper.physical_rate_output_one_label_of_rank_zero
      (tau p q) (tau p q-tau p q) c beta hc hc1 hb 1 1 (fun _ => beta) (fun _ => 0)
      (fun _ => hb) (fun _ => le_rfl) (fun _ => le_rfl) (by simp [hzero])).2
    change _=(1-c^2)*rTr (tau p q*rateMatrix (1 : Matrix.unitaryGroup (Fin 2) ℂ)
      (fun _ => beta)) at hy
    rw [hcost] at hy
    exact hy
  · simp [hzero]

theorem exists_two_plane (p q c alpha beta : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta) :
    Nonempty (PlaneWitness p q c alpha beta alpha ((1-c^2)*alpha) 2) := by
  have htau := (tau_faithful p q hp hq hpq).1.posSemidef
  have ht := (tau_faithful p q hp hq hpq).2
  have hcost : rTr (tau p q*rateMatrix (1 : Matrix.unitaryGroup (Fin 2) ℂ)
    (fun _ => alpha))=alpha := by
    rw [rateMatrix_one_const]
    simp [rTr, ht]
  have hzero : rateMatrix (1 : Matrix.unitaryGroup (Fin 2) ℂ) (fun _ => (0 : ℝ))=0 := by
    simp [rateMatrix_one_const]
  refine ⟨⟨0,1,1,(fun _ => 0),(fun _ => alpha),?_,?_,?_,?_⟩⟩
  · refine ⟨Matrix.PosSemidef.zero,by simpa using htau,(fun _ => le_rfl),(fun _ => ha.le),
      (fun _ => ha.le.trans hab),(fun _ => le_rfl),by simp [hzero],?_⟩
    simpa only [sub_zero,Matrix.zero_mul,show rTr (0 : Matrix (Fin 2) (Fin 2) ℂ)=0 by simp
      [rTr],zero_add] using hcost.le
  · simpa only [sub_zero,Matrix.zero_mul,show rTr (0 : Matrix (Fin 2) (Fin 2) ℂ)=0 by simp
    [rTr],zero_add] using hcost
  · simpa only [sub_zero,hcost] using physicalRateOutput_zero_label0 0 (tau p q) c beta hc hc1
      (ha.le.trans hab) 1 1 (fun _ => alpha) (fun _ => ha.le) (fun _ => hab)
  · rw [rateMatrix_one_const]
    change (((alpha : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).rank=2
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast ha.ne' : (alpha : ℂ)≠0))]
    simp

theorem exists_one_plane (p q c alpha beta z : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hqp : q < p) (hpq : p + q = 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (hzlo : 4 * p * q ≤ z) (hzhi : z ≤ 1) :
    Nonempty (PlaneWitness p q c alpha beta (capacity p q alpha beta z)
      (outputValue p q c alpha beta z) 1) := by
  obtain ⟨t,ht0,htHalf,htz,htm,hy⟩ := exists_oriented_nativeY p q c alpha beta z
    hp hq hqp hpq hc hc1 ha hab hzlo hzhi
  have ht1 : t≤1 := by linarith
  let U := F p q t
  let V := W p q t
  let G0 := rawExponent U (fun _ => beta)
  let G1 := rawExponent V (fun _ => alpha)
  obtain ⟨hU,hV⟩ := frames_isometry p q t hp hq hqp ht0 ht1
  obtain ⟨hC0,hC1,hsum⟩ := comparison_split p q t hp hq ht0 ht1
  have hC1' : (tau p q-C0 p q t).PosSemidef := by rw [←hsum]; simpa using hC1
  have hG0 : G0.PosSemidef := by
    simpa only [min_self] using capped_generator_posSemidef U (fun _ => beta)
      (fun _ => ha.le.trans hab) beta (ha.le.trans hab)
  have hG1 : G1.PosSemidef := by
    simpa only [min_self] using capped_generator_posSemidef V (fun _ => alpha)
      (fun _ => ha.le) alpha ha.le
  have hcap0 : G0≤beta • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    apply Matrix.le_iff.mpr
    simpa only [min_self] using capped_generator_upper_residual U hU (fun _ => beta) beta
      (ha.le.trans hab)
  have hcap1 : G1≤alpha • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    apply Matrix.le_iff.mpr
    simpa only [min_self] using capped_generator_upper_residual V hV (fun _ => alpha) alpha ha.le
  have hcomp : G0*tau p q*G1=0 := rawExponent_compatible (tau p q) U V _ _
    (opposite_annihilation p q t hp hq).2.2
  have hin : rTr (C0 p q t*G0)+rTr ((tau p q-C0 p q t)*G1)=capacity p q alpha beta z := by
    change rawInputCoefficient (tau p q) (C0 p q t) U V (fun _ => beta) (fun _ => alpha)=_
    rw [one_plane_rawInputCoefficient p q t beta alpha hp hq hqp ht0 ht1,htm]
    have hl : lMass p q t=z-mPlus p q z := by
      change kMass p q t+lMass p q t=z at htz
      linarith
    rw [hl]
    unfold capacity
    ring
  obtain ⟨E0,E1,g0,g1,he0,he1,hfeas⟩ := exists_feasible_of_generators
    (tau p q) (C0 p q t) G0 G1 alpha beta (capacity p q alpha beta z)
    hC0 hC1' hG0 hG1 hcap0 hcap1 hcomp hin.le
  refine ⟨⟨C0 p q t,E0,E1,g0,g1,hfeas,by simpa only [he0,he1] using hin,?_,?_⟩⟩
  · have heY : nativeY (tau p q) (C0 p q t) c U V (fun _ => beta) (fun _ => alpha) alpha beta=
        physicalRateOutput (C0 p q t) (tau p q-C0 p q t) c beta E0 E1 g0 g1 := by
      unfold nativeY
      apply physicalRateOutput_eq_of_generators _ _ c beta hc hc1
      · exact (rateMatrix_eigenframe _ _).trans (by simpa only [min_self] using he0.symm)
      · exact (rateMatrix_eigenframe _ _).trans (by simpa only [min_self] using he1.symm)
    rw [←heY,hy beta alpha (ha.trans_le hab) ha,twoCutScalar_padded p q c z beta alpha beta hab hab]
    unfold outputValue C149.ScalarSupportMax.bValue C149.ScalarSupportMax.aValue
      C149.DRE43LocalPhysicalObjective.bValue
    rw [min_self]
    ring
  · rw [he1]
    simpa using rawExponent_const_rank V hV alpha ha.ne'

end C149.RankSharpPlanes
