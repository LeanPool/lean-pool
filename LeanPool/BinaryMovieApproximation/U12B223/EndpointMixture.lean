/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B223.CompactExp

/-! Time endpoint atoms are exactly the opposite rate endpoint
atoms. A genuinely proper dominated target therefore excludes both
spurious compactification modes. The finite native atomic witness
commutes with compactification exactly. -/

@[expose] public section
namespace U12B223
open Set Filter MeasureTheory U12B203
noncomputable section




open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem compactExp_endpoints_interior {r : ℝ≥0∞} (hz : r ≠ 0) (ht : r ≠ ∞) :
    compactExp r {0}=0 ∧ compactExp r {∞}=0 := by
  have rp := ENNReal.toReal_pos hz ht
  have v := compactExp_interior r.toReal rp
  rw [ENNReal.ofReal_toReal ht] at v
  rw [v,Measure.map_apply ENNReal.measurable_ofReal (measurableSet_singleton _),
    Measure.map_apply ENNReal.measurable_ofReal (measurableSet_singleton _)]
  have z : ∀ᵐ s ∂positiveExp r.toReal,s∈(ENNReal.ofReal ⁻¹' ({0}: Set ℝ≥0∞))ᶜ := by
    filter_upwards [positiveExp_pos_ae r.toReal] with s h
    exact ENNReal.ofReal_ne_zero_iff.mpr h
  have e : ENNReal.ofReal ⁻¹' ({∞}:Set ℝ≥0∞)=∅ := by
    ext s
    simp
  rw [e,measure_empty]
  exact ⟨compl_mem_ae_iff.mp z,rfl⟩

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem compactExp_at_zero (r : ℝ≥0∞) :
    compactExp r {0}=({∞}:Set ℝ≥0∞).indicator (fun _=>1) r := by
  rcases eq_or_ne r 0 with rfl|hn
  · rw [compactExp_zero]
    simp
  rcases eq_or_ne r ∞ with rfl|ht
  · rw [compactExp_top]
    simp
  rw [(compactExp_endpoints_interior hn ht).1]
  simp [ht]

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem compactExp_at_top (r : ℝ≥0∞) :
    compactExp r {∞}=({0}:Set ℝ≥0∞).indicator (fun _=>1) r := by
  rcases eq_or_ne r 0 with rfl|hn
  · rw [compactExp_zero]
    simp
  rcases eq_or_ne r ∞ with rfl|ht
  · rw [compactExp_top]
    simp
  rw [(compactExp_endpoints_interior hn ht).2]
  simp [hn]

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem compactMixture_endpoint_mass (η : FiniteMeasure ℝ≥0∞) :
    (compactMixture η : Measure ℝ≥0∞) {0}=(η : Measure ℝ≥0∞) {∞} ∧
      (compactMixture η : Measure ℝ≥0∞) {∞}=(η : Measure ℝ≥0∞) {0} := by
  constructor
  · rw [compactMixture_apply η (measurableSet_singleton _)]
    simp_rw [compactExp_at_zero]
    rw [lintegral_indicator (measurableSet_singleton _),setLIntegral_const,one_mul]
  · rw [compactMixture_apply η (measurableSet_singleton _)]
    simp_rw [compactExp_at_top]
    rw [lintegral_indicator (measurableSet_singleton _),setLIntegral_const,one_mul]

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem proper_dominance_excludes_rates (η F : FiniteMeasure ℝ≥0∞)
    (dom : (compactMixture η : Measure ℝ≥0∞) ≤ (F : Measure ℝ≥0∞))
    (F0 : (F : Measure ℝ≥0∞) {0} = 0) (Ft : (F : Measure ℝ≥0∞) {∞} = 0) :
    (η : Measure ℝ≥0∞) {0}=0 ∧ (η : Measure ℝ≥0∞) {∞}=0 := by
  have e := compactMixture_endpoint_mass η
  have z := Measure.le_iff.mp dom {0} (measurableSet_singleton _)
  have t := Measure.le_iff.mp dom {∞} (measurableSet_singleton _)
  rw [e.1,F0] at z
  rw [e.2,Ft] at t
  exact ⟨le_antisymm t bot_le,le_antisymm z bot_le⟩

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
/-- Finite atomic measure placing each mixture weight at its compactified rate. -/
def compactAtoms {I : Type*} [Fintype I] (weight lam : I → ℝ) : FiniteMeasure ℝ≥0∞ :=
  ⟨∑ i,ENNReal.ofReal (weight i) • Measure.dirac (ENNReal.ofReal (lam i)),by
    constructor
    rw [_root_.sum_apply]
    simp only [_root_.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_univ _),mul_one]
    exact ENNReal.sum_lt_top.mpr (fun _ _=>ENNReal.ofReal_lt_top)⟩

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem compactAtoms_total {I : Type*} [Fintype I] (weight lam : I → ℝ) (wn : ∀ i, 0 ≤ weight i) :
    (compactAtoms weight lam : Measure ℝ≥0∞) univ=ENNReal.ofReal (∑ i,weight i) := by
  change (∑ i,ENNReal.ofReal (weight i) • Measure.dirac (ENNReal.ofReal (lam i))) univ=_
  rw [_root_.sum_apply,ENNReal.ofReal_sum_of_nonneg (fun i _=>wn i)]
  simp

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem compactAtoms_matches_native {I : Type*} [Fintype I] (weight lam : I → ℝ) (lp : ∀ i,
    0 < lam i) :
    (compactMixture (compactAtoms weight lam) : Measure ℝ≥0∞)=
      (atomicExpMixture weight lam).map ENNReal.ofReal := by
  ext D mD
  have meas : Measurable (fun r=>compactExp r D) := by
    have h := measurable_measure_prodMk_left (ν:=expSeed) (mD.preimage scaledTime_measurable)
    convert h using 1
    funext r
    have m : Measurable (fun s : ℝ=>scaledTime (r,s)) :=
      scaledTime_measurable.comp (measurable_const.prodMk measurable_id)
    rw [compactExp,Measure.map_apply m mD]
    rfl
  rw [compactMixture_apply _ mD,Measure.map_apply ENNReal.measurable_ofReal mD]
  change (∫⁻ r,compactExp r D ∂(∑ i,ENNReal.ofReal (weight i) • Measure.dirac (ENNReal.ofReal
    (lam i))))=
    (atomicExpMixture weight lam) (ENNReal.ofReal ⁻¹' D)
  rw [lintegral_finsetSum_measure,atomicExpMixture,_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_smul_measure,lintegral_dirac' _ meas,_root_.smul_apply,smul_eq_mul,smul_eq_mul,
    compactExp_interior (lam i) (lp i),Measure.map_apply ENNReal.measurable_ofReal mD]

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem compactMixture_real_apply (η : FiniteMeasure ℝ≥0∞) {D : Set ℝ} (mD : MeasurableSet D)
    (z : (η : Measure ℝ≥0∞) {0} = 0) (t : (η : Measure ℝ≥0∞) {∞} = 0) :
    ((compactMixture η : Measure ℝ≥0∞).map ENNReal.toReal) D=
      ∫⁻ s in D∩Ioi 0,∫⁻ r,expWeight r.toReal s ∂(η : Measure ℝ≥0∞) := by
  rw [Measure.map_apply ENNReal.measurable_toReal mD,compactMixture_apply _
    (mD.preimage ENNReal.measurable_toReal)]
  have az : ∀ᵐ r ∂(η : Measure ℝ≥0∞),r≠0 := compl_mem_ae_iff.mpr z
  have at' : ∀ᵐ r ∂(η : Measure ℝ≥0∞),r≠∞ := compl_mem_ae_iff.mpr t
  have eq : (fun r=>compactExp r (ENNReal.toReal ⁻¹' D))=ᵐ[(η : Measure ℝ≥0∞)]
      fun r=>∫⁻ s in D∩Ioi 0,expWeight r.toReal s := by
    filter_upwards [az,at'] with r zr tr
    have e := compactExp_interior r.toReal (ENNReal.toReal_pos zr tr)
    rw [ENNReal.ofReal_toReal tr] at e
    rw [e,Measure.map_apply ENNReal.measurable_ofReal (mD.preimage ENNReal.measurable_toReal),
      ←positive_exp_apply _ mD]
    apply measure_congr
    filter_upwards [positiveExp_pos_ae r.toReal] with s p
    change ((ENNReal.ofReal s).toReal∈D) ↔ (s∈D)
    rw [ENNReal.toReal_ofReal p.le]
  rw [lintegral_congr_ae eq]
  apply lintegral_lintegral_swap
  unfold expWeight
  exact ((ENNReal.measurable_toReal.comp measurable_fst).mul
    ((ENNReal.measurable_toReal.comp measurable_fst).neg.mul
      measurable_snd).exp).ennreal_ofReal.aemeasurable

end
end U12B223
