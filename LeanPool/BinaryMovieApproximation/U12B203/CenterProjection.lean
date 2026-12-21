/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B203.CenterChart
public import LeanPool.BinaryMovieApproximation.U12B158.Spectral

/-! Identifies the whole originally selected central duration law
with the same-vector symmetric killed-semigroup quadratic. All
microscopic lengths, full holds, and finite geometric rates are exact. -/

@[expose] public section
namespace U12B203
open Set MeasureTheory A62U12.Ideal A62U12.Flow U12B161 U12B169 U12B172 U12B200 U12B197
open U12B179 U12B182 Matrix
open A62U12.Path hiding flux density
open scoped ENNReal NNReal Matrix Matrix.Norms.Operator
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Sum the killed evolution tested at its endpoint against the entrance weights over all inside
states. -/
def middleDensity (C : Rival X) (c : X → Bool) (w : X → ℝ) (t : ℝ) :=
  ∑ x : Inside c,w x*endKernel C c w x t

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem middle_density_continuous (C : Rival X) (c : X → Bool) (w : X → ℝ) :
    Continuous (middleDensity C c w) :=
  continuous_finsetSum _ (fun x _=>continuous_const.mul (end_kernel_continuous C c w x))

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem middle_density_nonneg (C : Rival X) (c : X → Bool) (w : X → ℝ)
    (w0 : ∀ x, 0 ≤ w x) {t : ℝ} (ht : 0 ≤ t) : 0≤middleDensity C c w t :=
  Finset.sum_nonneg fun x _=>mul_nonneg (w0 _) (end_kernel_nn C c w w0 x ht)

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem center_quadratic (C : Rival X) (c : X → Bool) (w : X → ℝ) (t : ℝ) :
    middleDensity C c w t=(fun x : Inside c=>w x) ⬝ᵥ
      (propM (U12B158.killedRoot (priorPass C c)) t *ᵥ (fun x : Inside c=>w x)) := by
  simp only [middleDensity,endKernel,testM,dotProduct,Matrix.mulVec]

theorem exact_center_integral (C : Rival X) (c : X → Bool) (w : X → ℝ) (w0 : ∀ x, 0 ≤ w x)
    {D : Set ℝ} (mD : MeasurableSet D) :
    (∑' n,∫⁻ z,centerPathPay (n:=n) C c w D z ∂ref n)=
      ∫⁻ t in D∩Ioi (0:ℝ),ENNReal.ofReal (middleDensity C c w t) := by
  let f (x : Inside c) (n : ℕ) :=
    ∫⁻ p,timed (chartPay (endPay C c w x) n) D p ∂(priorRef n).prod positiveTime
  simp_rw [middle_fiber_chart C c w w0 _ mD]
  change (∑' n,∑ x : Inside c,ENNReal.ofReal (w x)*f x n)=_
  rw [Summable.tsum_finsetSum (fun _ _=>CompleteLattice.summable)]
  simp_rw [ENNReal.tsum_mul_left]
  have per (x : Inside c) : (∑' n,f x n)=∫⁻ t in D∩Ioi (0:ℝ),ENNReal.ofReal (endKernel C c w x
    t) := by
    rw [show (∑' n,f x n)=_ from exact_all_strata (endPay C c w x) (chart_end_meas C c w x) mD]
    exact setLIntegral_congr_fun (mD.inter measurableSet_Ioi)
      (fun t ht=>end_route_exhaustion C c w w0 x ht.2.le)
  simp_rw [per]
  have meas (x : Inside c) : Measurable (fun t=>ENNReal.ofReal (endKernel C c w x t)) :=
    (end_kernel_continuous C c w x).measurable.ennreal_ofReal
  simp_rw [←lintegral_const_mul _ (meas _)]
  have m (x : Inside c) : Measurable (fun t=>ENNReal.ofReal (w x)*ENNReal.ofReal
    (endKernel C c w x t)) :=
    measurable_const.mul (meas x)
  rw [←lintegral_finsetSum (Finset.univ : Finset (Inside c)) (fun x _=>m x)]
  apply setLIntegral_congr_fun (mD.inter measurableSet_Ioi)
  intro t ht
  change (∑ x : Inside c,ENNReal.ofReal (w x)*ENNReal.ofReal (endKernel C c w x t))=
    ENNReal.ofReal (∑ x : Inside c,w x*endKernel C c w x t)
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _=>
    mul_nonneg (w0 _) (end_kernel_nn C c w w0 x ht.2.le))]
  exact Finset.sum_congr rfl (fun x _=>(ENNReal.ofReal_mul (w0 x)).symm)

open Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
theorem true_center_chart (C : Rival X) (d : X → Bool) (l : ℕ) (G : Set (Fin l → ℝ)) (D : Set ℝ)
    {n : ℕ} (z : Trace X n) :
    realCenterTest C d l G D z=centerPathPay C (opp d) (realFlankVector C d l G) D z := by
  have s : midEligible d z↔inColor (opp d) z := by
    simp [midEligible,inColor,opp]
  simp [realCenterTest,centerPathPay,s]

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
/-- The exact entire unnormalized native selected overlap is the
symmetric killed center exponential with the one actual flank vector. -/
theorem native_center_density (seed : X) (d : X → Bool) {k : ℕ} (hk : 0 < k)
    {G : Set (Fin (2 * k - 1) → ℝ)} {D : Set ℝ} (mG : MeasurableSet G)
    (mD : MeasurableSet D) :
    selectedOverlap d k C G D =
      ∫⁻ t in D ∩ Ioi (0 : ℝ),
        ENNReal.ofReal (middleDensity C (opp d) (realFlankVector C d (2 * k - 1) G) t) := by
  rw [actual_selected_real_vector C P law seed d hk mG mD]
  simp_rw [true_center_chart C d (2 * k - 1) G D]
  exact
    exact_center_integral C (opp d) (realFlankVector C d (2 * k - 1) G)
      (fun _ => ENNReal.toReal_nonneg) mD

include law in
theorem native_normalized_center_density (seed : X) (d : X → Bool) {k : ℕ} (hk : 0 < k)
    (r0 : 0 < ∑ i : Inside d, entering C d i) {G : Set (Fin (2 * k - 1) → ℝ)} {D : Set ℝ}
    (mG : MeasurableSet G) (mD : MeasurableSet D) :
    let r : ℝ≥0 := ⟨∑ i : Inside d, entering C d i, r0.le⟩
    gatedCenter d k (chosen d k G) (r⁻¹ • overlap C d k) D =
      ∫⁻ t in D ∩ Ioi (0 : ℝ),
        ENNReal.ofReal
          ((r : ℝ)⁻¹ * middleDensity C (opp d) (realFlankVector C d (2 * k - 1) G) t) := by
  intro r
  rw [gated_smul, Measure.coe_nnreal_smul_apply]
  change (↑r⁻¹ : ℝ≥0∞) * selectedOverlap d k C G D = _
  rw [native_center_density C P law seed d hk mG mD, ←
    lintegral_const_mul _ (middle_density_continuous C (opp d) _).measurable.ennreal_ofReal]
  apply lintegral_congr
  intro t
  rw [← NNReal.coe_inv, ENNReal.ofReal_mul (by positivity : 0 ≤ (↑r⁻¹ : ℝ)),
    ENNReal.ofReal_coe_nnreal]

end
end U12B203
