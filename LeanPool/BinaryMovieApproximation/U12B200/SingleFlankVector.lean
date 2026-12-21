/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B200.AllLengthJoin
public import LeanPool.BinaryMovieApproximation.U12B188.HeldPushforward
public import LeanPool.BinaryMovieApproximation.U12B197.SelectedPrice

/-! Every original microscopic length is included. Summing both
outer lengths gives one and the same outward vector on the two
central endpoints. The native no-jump central stratum forces
that vector to be finite on the central color. -/

@[expose] public section
namespace U12B200
open Set MeasureTheory A62U12.Ideal U12B161 U12B169 U12B188
open U12B179 U12B182 U12B197
open A62U12.Path hiding density flux
open scoped ENNReal NNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
/-- Sum the integrated flank weights over all finite trace lengths at a given attachment state. -/
def fullFlankVector (C : Rival X) (d : X → Bool) (l : ℕ) (G : Set (Fin l → ℝ)) (e : X) : ℝ≥0∞ :=
  ∑' n,flankVector C d l G n e

open scoped Classical in
/-- Weight a central trace by its tested middle weight and the summed flank weights at both
endpoints. -/
def centerVectorTest (C : Rival X) (d : X → Bool) (l : ℕ) (G : Set (Fin l → ℝ)) (D : Set ℝ)
    {m : ℕ} (v : Trace X m) :=
  fullFlankVector C d l G (v 0).1*middlePay C d D v*
    fullFlankVector C d l G (v (Fin.last m)).1

open scoped Classical in
omit [DecidableEq X] in
theorem center_vector_meas (C : Rival X) (d : X → Bool) (l m : ℕ) (G : Set (Fin l → ℝ)) {D : Set ℝ}
    (mD : MeasurableSet D) : Measurable (centerVectorTest (m:=m) C d l G D) :=
  (((measurable_of_countable (fullFlankVector C d l G)).comp (measurable_pi_apply 0).fst).mul
    (middle_pay_meas C d m mD)).mul
      ((measurable_of_countable (fullFlankVector C d l G)).comp (measurable_pi_apply
        (Fin.last m)).fst)

open scoped Classical in
omit [DecidableEq X] in
theorem integrated_flank_sums (C : Rival X) (d : X → Bool) (l m : ℕ) (G : Set (Fin l → ℝ))
    {D : Set ℝ}
    (mD : MeasurableSet D) :
    (∑' (a : ℕ) (b : ℕ),∫⁻ v,flankVector C d l G a (v 0).1*middlePay C d D v*
      flankVector C d l G b (v (Fin.last m)).1 ∂ref m)=
      ∫⁻ v,centerVectorTest (m:=m) C d l G D v ∂ref m := by
  classical
  let F (a b : ℕ) (v : Trace X m) := flankVector C d l G a (v 0).1*middlePay C d D v*
    flankVector C d l G b (v (Fin.last m)).1
  have mf (a b : ℕ) : Measurable (F a b) :=
    (((measurable_of_countable (flankVector C d l G a)).comp (measurable_pi_apply 0).fst).mul
      (middle_pay_meas C d m mD)).mul
        ((measurable_of_countable (flankVector C d l G b)).comp (measurable_pi_apply
          (Fin.last m)).fst)
  have eq (v : Trace X m) : (∑' a,∑' b,F a b v)=centerVectorTest C d l G D v := by
    unfold F centerVectorTest fullFlankVector
    simp_rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
  change (∑' (a : ℕ) (b : ℕ),∫⁻ v,F a b v ∂ref m)=_
  simp_rw [←lintegral_tsum (fun b=>(mf _ b).aemeasurable)]
  rw [←lintegral_tsum (fun a=>(Measurable.tsum (mf a)).aemeasurable)]
  exact lintegral_congr eq

open scoped Classical in
omit [DecidableEq X] in
/-- Exact original arbitrary matched-selector projection, over
all lengths, with two copies of one full outward vector. -/
theorem selected_same_vector (C : Rival X) (d : X → Bool) {k : ℕ} (hk : 0 < k)
    {G : Set (Fin (2 * k - 1) → ℝ)} {D : Set ℝ} (mG : MeasurableSet G)
    (mD : MeasurableSet D) :
    selectedOverlap d k C G D =
      ∑' m, ∫⁻ v, centerVectorTest (m := m) C d (2 * k - 1) G D v ∂ref m := by
  classical
  rw [selected_cut_sum C d hk mG mD, tsum_prod']
  simp_rw [tsum_prod']
  rw [tsum_comm]
  exact tsum_congr (fun m => integrated_flank_sums C d (2 * k - 1) m G mD)

open scoped Classical in
/-- Single-state traces labeled `e` with holding time strictly between zero and one. -/
def noJumpSlice (e : X) : Set (Trace X 0) :=
  {v | (v 0).1=e ∧ 0 < (v 0).2 ∧ (v 0).2 < 1}

open scoped Classical in
omit [Fintype X] [DecidableEq X] in
theorem no_jump_slice_ref (e : X) : ref 0 (noJumpSlice e)=1 := by
  let E := MeasurableEquiv.piUnique (fun _ : Fin 1=>X×ℝ)
  have H : MeasurePreserving E (ref 0) (holdBase (X:=X)) :=
    measurePreserving_piUnique (fun _ : Fin 1=>holdBase (X:=X))
  let D : Set (X×ℝ) := {e}×ˢ Ioo (0:ℝ) 1
  have mD : MeasurableSet D := (measurableSet_singleton e).prod measurableSet_Ioo
  have F : E ⁻¹' D=noJumpSlice e := by
    ext v
    rfl
  rw [←F,←Measure.map_apply H.measurable mD,H.map_eq,holdBase]
  have h : Ioo (0:ℝ) 1∩Ioi 0=Ioo 0 1 := inter_eq_left.mpr (fun t ht=>ht.1)
  change ((Measure.count : Measure X).prod (volume.restrict (Ioi (0:ℝ))))
    ({e}×ˢ Ioo (0:ℝ) 1)=1
  rw [Measure.prod_prod,Measure.count_singleton,one_mul,Measure.restrict_apply
    measurableSet_Ioo,h,Real.volume_Ioo]
  norm_num

open scoped Classical in
omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem no_jump_core (C : Rival X) (v : Trace X 0) :
    coreWeight C v=Real.exp (-exits C (v 0).1*(v 0).2) := by
  simp [coreWeight,stepProd,holdProd]

open scoped Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem middle_zero_jump_positive (C : Rival X) (d : X → Bool) {e : X} (he : d e = false)
    {v : Trace X 0} (slice : v ∈ noJumpSlice e) :
    0 < middlePay C d (Ioo 0 1) v := by
  have ev : (v 0).1=e := slice.1
  have E : midEligible d v := by
    intro i
    have ij : i=0 := Fin.ext (by have p := i.isLt;omega)
    rw [ij,ev,he]
  have H : totalHold v∈Ioo (0:ℝ) 1 := by simpa [totalHold,Fin.sum_univ_one] using slice.2
  rw [middlePay,ite_eq_left ⟨E,H⟩,no_jump_core]
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

open scoped Classical in
include law in
/-- The same full vector is finite on every central state, even
though the Fubini proof did not assume independent or normalized
flanks. A native no-microscopic-jump visit has positive reference
mass and would otherwise force infinite selected overlap. -/
theorem full_vector_finite (seed : X) (d : X → Bool) {k : ℕ} (hk : 0 < k)
    {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G) {e : X} (he : d e = false) :
    fullFlankVector C d (2 * k - 1) G e < ∞ := by
  let D := Ioo (0 : ℝ) 1
  have mD : MeasurableSet D := measurableSet_Ioo
  have F : selectedOverlap d k C G D ≤ U12B169.law C d k univ := by
    apply (Measure.le_iff.mp (matched_gate_overlap d k C mG) D mD).trans
    rw [selectedDuration, Measure.map_apply (center_measurable d k) mD,
      Measure.restrict_apply ((center_measurable d k) mD)]
    exact measure_mono (subset_univ _)
  have HF : selectedOverlap d k C G D < ∞ :=
    F.trans_lt
      (by
        rw [original_held_total_mass C P law seed d k hk]
        exact ENNReal.ofReal_lt_top)
  rw [selected_same_vector C d hk mG mD] at HF
  have h :=
    (le_tsum (fun m => ∫⁻ v, centerVectorTest (m := m) C d (2 * k - 1) G D v ∂ref m)
          0).trans_lt
      HF
  by_contra! inf
  have inf' := top_le_iff.mp inf
  have eq (v : Trace X 0) (p : v ∈ noJumpSlice e) :
    centerVectorTest C d (2 * k - 1) G D v = ∞ := by
    have ev : (v 0).1 = e := p.1
    have lp : 0 < middlePay C d D v := middle_zero_jump_positive C d he p
    unfold centerVectorTest
    rw [Fin.last_zero, ev, inf', ENNReal.top_mul lp.ne', ENNReal.top_mul (by simp)]
  have hh : ref 0 {v : Trace X 0 | centerVectorTest C d (2 * k - 1) G D v = ∞} ≠ 0 := by
    have sub : noJumpSlice e ⊆ {v : Trace X 0 | centerVectorTest C d (2 * k - 1) G D v = ∞} :=
      fun v h => eq v h
    have w := measure_mono (μ := ref 0) sub
    rw [no_jump_slice_ref] at w
    exact ne_of_gt (zero_lt_one.trans_le w)
  exact
    h.ne
      (lintegral_eq_top_of_measure_eq_top_ne_zero
        (center_vector_meas C d (2 * k - 1) 0 G mD).aemeasurable hh)

open scoped Classical in
/-- Real value of the flank weight summed over all trace lengths. -/
def realFlankVector (C : Rival X) (d : X → Bool) (l : ℕ) (G : Set (Fin l → ℝ)) (e : X) : ℝ :=
  (fullFlankVector C d l G e).toReal

open scoped Classical in
/-- Test an eligible middle trace using the product of real endpoint flank weights and its core
weight. -/
def realCenterTest (C : Rival X) (d : X → Bool) (l : ℕ) (G : Set (Fin l → ℝ)) (D : Set ℝ)
    {m : ℕ} (v : Trace X m) : ℝ≥0∞ :=
  if midEligible d v ∧ totalHold v∈D then ENNReal.ofReal
    (realFlankVector C d l G (v 0).1*coreWeight C v*
      realFlankVector C d l G (v (Fin.last m)).1) else 0

open scoped Classical in
include law in
theorem finite_center_test (seed : X) (d : X → Bool) {k m : ℕ} (hk : 0 < k)
    {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G) (D : Set ℝ) (v : Trace X m) :
    centerVectorTest C d (2 * k - 1) G D v = realCenterTest C d (2 * k - 1) G D v := by
  by_cases a : midEligible d v ∧ totalHold v ∈ D
  · unfold centerVectorTest middlePay realCenterTest
    rw [ite_eq_left a, ite_eq_left a]
    let L := fullFlankVector C d (2 * k - 1) G (v 0).1
    let R := fullFlankVector C d (2 * k - 1) G (v (Fin.last m)).1
    change
      L * ENNReal.ofReal (coreWeight C v) * R =
        ENNReal.ofReal (L.toReal * coreWeight C v * R.toReal)
    have p : 0 ≤ L.toReal * coreWeight C v :=
      mul_nonneg ENNReal.toReal_nonneg (core_weight_nn C v)
    rw [ENNReal.ofReal_mul p, ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    have lf : L ≠ ∞ := (full_vector_finite C P law seed d hk mG (a.1 0)).ne
    have rf : R ≠ ∞ := (full_vector_finite C P law seed d hk mG (a.1 (Fin.last m))).ne
    rw [ENNReal.ofReal_toReal lf, ENNReal.ofReal_toReal rf]
  · simp [centerVectorTest, middlePay, realCenterTest, a]

open scoped Classical in
include law in
/-- Exact all-length mathematical seam for the final central
spectral calculation: only one finite real outward vector, with
the full true geometric internal center route and no extra hazard. -/
theorem actual_selected_real_vector (seed : X) (d : X → Bool) {k : ℕ} (hk : 0 < k)
    {G : Set (Fin (2 * k - 1) → ℝ)} {D : Set ℝ} (mG : MeasurableSet G)
    (mD : MeasurableSet D) :
    selectedOverlap d k C G D =
      ∑' m, ∫⁻ v, realCenterTest (m := m) C d (2 * k - 1) G D v ∂ref m := by
  rw [selected_same_vector C d hk mG mD]
  simp_rw [finite_center_test C P law seed d hk mG D]

open scoped Classical in
include law in
theorem original_normalized_finite_vector (seed : X) (d : X → Bool) {k : ℕ} (hk : 0 < k)
    (r0 : 0 < ∑ i : Inside d, entering C d i) {G : Set (Fin (2 * k - 1) → ℝ)} {D : Set ℝ}
    (mG : MeasurableSet G) (mD : MeasurableSet D) :
    let r : ℝ≥0 := ⟨∑ i : Inside d, entering C d i, r0.le⟩
    gatedCenter d k (chosen d k G) (r⁻¹ • overlap C d k) D =
      (↑r⁻¹ : ℝ≥0∞) * ∑' m, ∫⁻ v, realCenterTest (m := m) C d (2 * k - 1) G D v ∂ref m := by
  intro r
  rw [gated_smul, Measure.coe_nnreal_smul_apply]
  change (↑r⁻¹ : ℝ≥0∞) * selectedOverlap d k C G D = _
  rw [actual_selected_real_vector C P law seed d hk mG mD]

end
end U12B200
