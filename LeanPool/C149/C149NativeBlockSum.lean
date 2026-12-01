/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149RateOperatorFrameIndependence
public import LeanPool.C149.C149RepeatedDirectSum

/-! Literal native spectral-integral direct sums.  All block generators are
actual full complex matrices; their ordinary ranks will be retained. -/

@[expose] public section


noncomputable section
open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder BigOperators
namespace C149.NativeBlockSum
open C003B.BlockGap C149.DRE43ThresholdSupport C149.GeneralOperatorDensity
open C149.RateOperatorFrameIndependence C149.GeneralRateOperators C149.GeneralRateProfile

variable {H I : Type*} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

/-- The block diagonal unitary on the product index whose diagonal blocks are the given family of
unitaries. -/
def blockUnitary (F : I → Matrix.unitaryGroup H ℂ) : Matrix.unitaryGroup (H × I) ℂ :=
  ⟨Matrix.blockDiagonal (fun i => (F i : Matrix H H ℂ)), by
    constructor
    · change (Matrix.blockDiagonal _)ᴴ * Matrix.blockDiagonal _ = 1
      rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
      have hh : (fun i => (F i : Matrix H H ℂ)ᴴ*(F i : Matrix H H ℂ))=1 :=
        funext (fun i => Unitary.coe_star_mul_self (F i))
      rw [hh]
      exact
        (Matrix.blockDiagonal_one : Matrix.blockDiagonal (1 : I → Matrix H H ℂ)=1)
    · change Matrix.blockDiagonal _ * (Matrix.blockDiagonal _)ᴴ = 1
      rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
      have hh : (fun i => (F i : Matrix H H ℂ)*(F i : Matrix H H ℂ)ᴴ)=1 :=
        funext (fun i => Unitary.coe_mul_star_self (F i))
      rw [hh]
      exact
        (Matrix.blockDiagonal_one : Matrix.blockDiagonal (1 : I → Matrix H H ℂ)=1)⟩

theorem rateMatrix_blockUnitary (F : I → Matrix.unitaryGroup H ℂ) (g : I → H → ℝ) :
    rateMatrix (blockUnitary F) (fun x => g x.2 x.1)=
      Matrix.blockDiagonal (fun i => rateMatrix (F i) (g i)) := by
  unfold rateMatrix blockUnitary
  simp only [Matrix.blockDiagonal_conjTranspose]
  rw [← Matrix.blockDiagonal_diagonal (fun i a => (g i a : ℂ))]
  rw [← Matrix.blockDiagonal_mul,← Matrix.blockDiagonal_mul]

theorem cutProjector_eq_rateMatrix (F : Matrix.unitaryGroup H ℂ) (g : H → ℝ) (t : ℝ) :
    cutFrame F (rateCut g t)*(cutFrame F (rateCut g t))ᴴ=
      rateMatrix F (fun i => if t<g i then 1 else 0) := by
  let E : Matrix H H ℂ := F
  ext a b
  change (∑ i : rateCut g t, E a i.val*star (E b i.val))=
    ((E*diagonal (fun i => ((if t<g i then 1 else 0 : ℝ):ℂ)))*Eᴴ) a b
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  rw [Finset.sum_coe_sort (rateCut g t) (fun i => E a i*star (E b i))]
  simp only [rateCut,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp_all

theorem cutProjector_blockUnitary (F : I → Matrix.unitaryGroup H ℂ)
    (g : I → H → ℝ) (t : ℝ) :
    cutFrame (blockUnitary F) (rateCut (fun x => g x.2 x.1) t)*
      (cutFrame (blockUnitary F) (rateCut (fun x => g x.2 x.1) t))ᴴ=
      Matrix.blockDiagonal (fun i => cutFrame (F i) (rateCut (g i) t)*
        (cutFrame (F i) (rateCut (g i) t))ᴴ) := by
  simp_rw [cutProjector_eq_rateMatrix]
  exact rateMatrix_blockUnitary F (fun i a => if t<g i a then 1 else 0)

theorem blockDiagonal_inv (A : I → Matrix H H ℂ) (hA : ∀ i, IsUnit (A i)) :
    (Matrix.blockDiagonal A)⁻¹=Matrix.blockDiagonal (fun i => (A i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.blockDiagonal_mul]
  have he : (fun i => A i*(A i)⁻¹)=(1 : I → Matrix H H ℂ) := by
    funext i
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hA i))
  rw [he,Matrix.blockDiagonal_one]

theorem projection_resolvent_posDef {J K : Type*}
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (U : Matrix H J ℂ) (V : Matrix H K ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) :
    ((1 : Matrix H H ℂ)-c^2 • ((U*Uᴴ)*(V*Vᴴ)*(U*Uᴴ))).PosDef := by
  let P := U*Uᴴ
  let Q := V*Vᴴ
  have hP : P * P = P := by
    dsimp [P]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU]
    simp
  have hPH : Pᴴ=P := by simp [P]
  have hB : (P*Q*P).PosSemidef := by
    have hh := (Matrix.posSemidef_self_mul_conjTranspose V).mul_mul_conjTranspose_same P
    simpa only [hPH] using hh
  have hle : P*Q*P≤(1 : Matrix H H ℂ) := by
    have hh := (C149.TwoEigenvalueBonus.frame_complement_posSemidef V
      hV).mul_mul_conjTranspose_same P
    have he : P * ((1 : Matrix H H ℂ) - Q) * Pᴴ = P - P * Q * P := by
      rw [hPH]
      simp [Matrix.mul_sub, Matrix.sub_mul, hP]
    rw [he] at hh
    have hP1 := C149.TwoEigenvalueBonus.frame_complement_posSemidef U hU
    exact Matrix.le_iff.mpr (by simpa [P,sub_add_sub_cancel] using hP1.add hh)
  exact (C149.TwoEigenvalueBonus.schur_bounds (P*Q*P) c 1 hB
    (by simpa only [one_pow,one_smul] using hle) (by nlinarith : 0<1-c^2*(1:ℝ)^2)).1

/-- The ambient density for two projections, given by scaling the resolvent of the compressed
overlap minus the identity plus the first projection. -/
def ambientDensity (c : ℝ) (P Q : Matrix H H ℂ) : Matrix H H ℂ :=
  (1-c^2) • (((1 : Matrix H H ℂ)-c^2 • (P*Q*P))⁻¹-1+P)

theorem ambientDensity_block (c : ℝ) (P Q : I → Matrix H H ℂ)
    (hA : ∀ i, IsUnit ((1 : Matrix H H ℂ) - c ^ 2 • (P i * Q i * P i))) :
    ambientDensity c (Matrix.blockDiagonal P) (Matrix.blockDiagonal Q)=
      Matrix.blockDiagonal (fun i => ambientDensity c (P i) (Q i)) := by
  have hcore : (1 : Matrix (H×I) (H×I) ℂ)-c^2 •
      (Matrix.blockDiagonal P*Matrix.blockDiagonal Q*Matrix.blockDiagonal P)=
      Matrix.blockDiagonal (fun i => (1 : Matrix H H ℂ)-c^2 • (P i*Q i*P i)) := by
    simp only [←Matrix.blockDiagonal_mul,←Matrix.blockDiagonal_smul,
      ←Matrix.blockDiagonal_one,←Matrix.blockDiagonal_sub]
    rfl
  unfold ambientDensity
  rw [hcore,blockDiagonal_inv _ hA]
  rw [←Matrix.blockDiagonal_one,←Matrix.blockDiagonal_sub,←Matrix.blockDiagonal_add,
    ←Matrix.blockDiagonal_smul]
  rfl

theorem density_blockUnitary (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (F0 F1 : I → Matrix.unitaryGroup H ℂ) (g0 g1 : I → H → ℝ) (t : ℝ) :
    labelDensity0 c
      (cutFrame (blockUnitary F0) (rateCut (fun x => g0 x.2 x.1) t))
      (cutFrame (blockUnitary F1) (rateCut (fun x => g1 x.2 x.1) t))=
        Matrix.blockDiagonal (fun i => labelDensity0 c
          (cutFrame (F0 i) (rateCut (g0 i) t)) (cutFrame (F1 i) (rateCut (g1 i) t))) ∧
    labelDensity1 c
      (cutFrame (blockUnitary F0) (rateCut (fun x => g0 x.2 x.1) t))
      (cutFrame (blockUnitary F1) (rateCut (fun x => g1 x.2 x.1) t))=
        Matrix.blockDiagonal (fun i => labelDensity1 c
          (cutFrame (F0 i) (rateCut (g0 i) t)) (cutFrame (F1 i) (rateCut (g1 i) t))) := by
  constructor
  · simp_rw [density0_eq_ambient c hc hc1 _ _ (cutFrame_isometry _ _) (cutFrame_isometry _ _)]
    change ambientDensity c _ _=Matrix.blockDiagonal (fun i => ambientDensity c _ _)
    rw [cutProjector_blockUnitary,cutProjector_blockUnitary]
    apply ambientDensity_block
    intro i
    exact (projection_resolvent_posDef _ _ (cutFrame_isometry _ _)
      (cutFrame_isometry _ _) c hc hc1).isUnit
  · simp_rw [density1_eq_ambient c hc hc1 _ _ (cutFrame_isometry _ _) (cutFrame_isometry _ _)]
    change ambientDensity c _ _=Matrix.blockDiagonal (fun i => ambientDensity c _ _)
    rw [cutProjector_blockUnitary,cutProjector_blockUnitary]
    apply ambientDensity_block
    intro i
    exact (projection_resolvent_posDef _ _ (cutFrame_isometry _ _)
      (cutFrame_isometry _ _) c hc hc1).isUnit

omit [DecidableEq H] in
theorem rTr_blockDiagonal (A : I → Matrix H H ℂ) :
    rTr (Matrix.blockDiagonal A)=∑ i, rTr (A i) := by
  simp only [rTr,Matrix.trace_blockDiagonal,Complex.re_sum]

theorem comparisonMass_blockUnitary (C0 C1 : I → Matrix H H ℂ)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (F0 F1 : I → Matrix.unitaryGroup H ℂ) (g0 g1 : I → H → ℝ) (t : ℝ) :
    C149.DRE43ThresholdSupport.comparisonMass (Matrix.blockDiagonal C0) (Matrix.blockDiagonal C1) c
      (cutFrame (blockUnitary F0) (rateCut (fun x => g0 x.2 x.1) t))
      (cutFrame (blockUnitary F1) (rateCut (fun x => g1 x.2 x.1) t))=
      ∑ i, C149.DRE43ThresholdSupport.comparisonMass (C0 i) (C1 i) c
        (cutFrame (F0 i) (rateCut (g0 i) t)) (cutFrame (F1 i) (rateCut (g1 i) t)) := by
  simp_rw [comparisonMass_eq_traced_densities]
  obtain ⟨h0,h1⟩ := density_blockUnitary c hc hc1 F0 F1 g0 g1 t
  rw [h0,h1,←Matrix.blockDiagonal_mul,←Matrix.blockDiagonal_mul,
    rTr_blockDiagonal,rTr_blockDiagonal,Finset.sum_add_distrib]

theorem physicalRateOutput_blockUnitary (C0 C1 : I → Matrix H H ℂ)
    (c beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (F0 F1 : I → Matrix.unitaryGroup H ℂ) (g0 g1 : I → H → ℝ) :
    physicalRateOutput (Matrix.blockDiagonal C0) (Matrix.blockDiagonal C1) c beta
      (blockUnitary F0) (blockUnitary F1) (fun x => g0 x.2 x.1) (fun x => g1 x.2 x.1)=
      ∑ i, physicalRateOutput (C0 i) (C1 i) c beta (F0 i) (F1 i) (g0 i) (g1 i) := by
  simp_rw [physicalRateOutput_eq_comparison_integral _ _ c beta hc hc1,
    comparisonMass_blockUnitary C0 C1 c hc hc1 F0 F1 g0 g1]
  rw [intervalIntegral.integral_finsetSum]
  intro i _
  exact finite_cut_integrable (g0 i) (g1 i)
    (fun S => C149.DRE43ThresholdSupport.comparisonMass (C0 i) (C1 i) c
      (cutFrame (F0 i) S.1) (cutFrame (F1 i) S.2)) 0 beta

end C149.NativeBlockSum
