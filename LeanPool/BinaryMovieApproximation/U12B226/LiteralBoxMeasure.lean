/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B223.PhysicalMeasure
public import LeanPool.BinaryMovieApproximation.U12B213.PhysicalRead

/-! The actual finite count measure from the original literal
CP52 independent grid/epoch product, restricted in physical time,
with its two actual outward flank tests. -/

@[expose] public section
namespace U12B226
open Set Filter MeasureTheory U12B136 U12B206 U12B209 U12B213 U12B216 U12B220 U12B223
open A62U12.Ideal (Epochs epochLaw)
open scoped ENNReal NNReal Topology
noncomputable section




open scoped Classical in
/-- Place a unit atom at each duration vector read from an eligible center in this fixed box. -/
def boxPacketRead (a b : ℤ) (l r : ℕ) (f : Film) : Measure (Fin (l+r)→ℝ) :=
  ∑ i∈physicalCenters a b l r f,Measure.dirac (blockDurations (physicalBlock a b l r i f))

open scoped Classical in
theorem boxPacketRead_apply (a b : ℤ) (l r : ℕ) (f : Film) {G : Set (Fin (l + r) → ℝ)}
    (mG : MeasurableSet G) :
    boxPacketRead a b l r f G=ENNReal.ofReal (nativeMarks a b l r G f) := by
  unfold boxPacketRead nativeMarks
  rw [_root_.sum_apply,ENNReal.ofReal_sum_of_nonneg (fun _ _=>by split <;> norm_num)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.dirac_apply' _ mG,Set.indicator_apply]
  split <;> simp_all

open scoped Classical in
/-- Average fixed-box packet measures for anchored playback under the product of the word and
epoch laws. -/
def epochPacket (P : Measure GridWord) (h : ℝ) (l r m : ℕ) : Measure (Fin (l+r)→ℝ) :=
  let V := P.prod (epochLaw ((horizon m)/h).toNNReal)
  let f := anchoredPlayback ((boxLo m:ℤ):ℝ) (horizon m)
  Measure.ofMeasurable (fun G _=>∫⁻ p,boxPacketRead (boxLo m) (boxHi m) l r (f p) G ∂V)
    (by simp) (fun family mf dis=>by
      simp_rw [measure_iUnion dis mf]
      rw [lintegral_tsum (fun i=>?_)]
      simp_rw [boxPacketRead_apply _ _ _ _ _ (mf i)]
      exact (ENNReal.measurable_ofReal.comp ((nativeMarks_measurable _ _ _ _ (mf i)).comp
        (anchoredPlayback_measurable _ _))).aemeasurable)

open scoped Classical in
theorem clockBox_duration (m : ℕ) : ((boxHi m:ℤ):ℝ)-((boxLo m:ℤ):ℝ)=horizon m := by
  unfold boxHi boxLo horizon
  push_cast
  ring

open scoped Classical in
theorem clockBox_start (m : ℕ) : -((boxLo m:ℤ):ℝ)=(m:ℝ) := by simp [boxLo]

open scoped Classical in
theorem clockBox_stop (m : ℕ) : 1-((boxLo m:ℤ):ℝ)=(m:ℝ)+1 := by simp [boxLo];ring

open scoped Classical in
theorem epochPacket_apply (P : Measure GridWord) [IsProbabilityMeasure P] {h : ℝ} (hp : 0 < h)
    (l r m : ℕ) {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G) :
    epochPacket P h l r m G=ENNReal.ofReal (epochMean P h l r m G) := by
  let T := horizon m
  let a := boxLo m
  let b := boxHi m
  let V := P.prod (epochLaw (T/h).toNNReal)
  let f := anchoredPlayback (a:ℝ) T
  let g := fullTimed T m ((m:ℝ)+1) l r G
  have strict := (Measure.quasiMeasurePreserving_snd (μ:=P) (ν:=epochLaw (T/h).toNNReal)).ae
    (U12B136.strict_epoch_ae (horizon_pos m) (T/h).toNNReal)
  have e : (fun p : GridWord×Epochs=>ENNReal.ofReal (nativeMarks a b l r G (f p)))=ᵐ[V]
      (fun p=>ENNReal.ofReal (g p)) := by
    filter_upwards [strict] with p good
    have U : strictEpochs ((b:ℝ)-(a:ℝ)) p.2 := by
      rw [show (b:ℝ)-(a:ℝ)=T from clockBox_duration m]
      exact good
    have e := fullTimed_is_physical_read p.1 p.2 U l r G
    change fullTimed ((b:ℝ)-(a:ℝ)) (-(a:ℝ)) (1-(a:ℝ)) l r G p=
      nativeMarks a b l r G (anchoredPlayback a ((b:ℝ)-(a:ℝ)) p) at e
    rw [show (b:ℝ)-(a:ℝ)=T from clockBox_duration m,show -(a:ℝ)=(m:ℝ) from clockBox_start m,
      show 1-(a:ℝ)=(m:ℝ)+1 from clockBox_stop m] at e
    exact congrArg ENNReal.ofReal e.symm
  have I : Integrable g V := fullTimed_integrable P (horizon_pos m) hp _ _ _ _ mG
  have nn : 0≤ᵐ[V] g := Eventually.of_forall (fun p=>Nat.cast_nonneg _)
  unfold epochPacket
  rw [Measure.ofMeasurable_apply _ mG]
  change (∫⁻ p,boxPacketRead a b l r (f p) G ∂V)=_
  simp_rw [boxPacketRead_apply _ _ _ _ _ mG]
  rw [lintegral_congr_ae e,←ofReal_integral_eq_lintegral_ofReal I nn]
  rfl

open scoped Classical in
/-- Read the compactified central-time law after imposing the same test on both flanks. -/
def selectTime {k : ℕ} (hk : 0 < k) (G : Set (Fin (2 * k - 1) → ℝ))
    (μ : Measure (Fin ((2 * k - 1) + 2 * k) → ℝ)) : Measure ℝ≥0∞ :=
  (μ.restrict (symmetricBinGate hk G univ)).map (ENNReal.ofReal ∘ centerRead hk)

open scoped Classical in
theorem selectTime_apply {k : ℕ} (hk : 0 < k) (G : Set (Fin (2 * k - 1) → ℝ))
    (μ : Measure (Fin ((2 * k - 1) + 2 * k) → ℝ)) {D : Set ℝ≥0∞} (mD : MeasurableSet D) :
    selectTime hk G μ D=μ (symmetricBinGate hk G (ENNReal.ofReal ⁻¹' D)) := by
  have M : Measurable (ENNReal.ofReal ∘ centerRead hk) :=
    ENNReal.measurable_ofReal.comp (measurable_pi_apply _)
  unfold selectTime
  rw [Measure.map_apply M mD,Measure.restrict_apply (M mD)]
  congr 1
  ext v
  change (ENNReal.ofReal (centerRead hk v)∈D ∧ leftRead k v∈G ∧ rightRead k v∈G ∧
    centerRead hk v∈univ) ↔
    (leftRead k v∈G ∧ rightRead k v∈G ∧ ENNReal.ofReal (centerRead hk v)∈D)
  simp only [mem_univ,and_true]
  tauto

open scoped Classical in
/-- Selected central-time law of packets read from clock playback in one finite box. -/
def epochBoxSelected (P : Measure GridWord) (h : ℝ) {k : ℕ} (hk : 0 < k)
    (G : Set (Fin (2 * k - 1) → ℝ)) (m : ℕ) : Measure ℝ≥0∞ :=
  selectTime hk G (epochPacket P h (2*k-1) (2*k) m)

open scoped Classical in
theorem epochBoxSelected_apply (P : Measure GridWord) [IsProbabilityMeasure P] {h : ℝ} (hp : 0 < h)
    {k : ℕ} (hk : 0 < k) {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G)
    (m : ℕ) {D : Set ℝ≥0∞} (mD : MeasurableSet D) :
    epochBoxSelected P h hk G m D=
      ENNReal.ofReal (epochMean P h (2*k-1) (2*k) m (symmetricBinGate hk G
        (ENNReal.ofReal ⁻¹' D))) := by
  rw [epochBoxSelected,selectTime_apply hk G _ mD,epochPacket_apply P hp _ _ _
    (symmetricBinGate_measurable hk mG (mD.preimage ENNReal.measurable_ofReal))]

open scoped Classical in
theorem epochBoxSelected_finite (P : Measure GridWord) [IsProbabilityMeasure P] {h : ℝ} (hp : 0 < h)
    {k : ℕ} (hk : 0 < k) {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G) (m : ℕ) :
    IsFiniteMeasure (epochBoxSelected P h hk G m) :=
  ⟨by rw [epochBoxSelected_apply P hp hk mG m MeasurableSet.univ];exact ENNReal.ofReal_lt_top⟩

open scoped Classical in
theorem epochBoxSelected_proper (P : Measure GridWord) (h : ℝ) {k : ℕ} (hk : 0 < k)
    {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G) (m : ℕ) :
    epochBoxSelected P h hk G m {0}=0 ∧ epochBoxSelected P h hk G m {∞}=0 := by
  have hbox (t : ℝ≥0∞) (f : Film) (fail : ∀ v : Fin ((2*k-1)+2*k)→ℝ,
      0<centerRead hk v→ENNReal.ofReal (centerRead hk v)≠t) :
      boxPacketRead (boxLo m) (boxHi m) (2*k-1) (2*k) f (symmetricBinGate hk G (ENNReal.ofReal ⁻¹'
        {t}))=0 := by
    rw [boxPacketRead_apply _ _ _ _ _ (symmetricBinGate_measurable hk mG
      ((measurableSet_singleton _).preimage ENNReal.measurable_ofReal))]
    have z : nativeMarks (boxLo m) (boxHi m) (2*k-1) (2*k)
        (symmetricBinGate hk G (ENNReal.ofReal ⁻¹' {t})) f=0 := by
      unfold nativeMarks
      apply Finset.sum_eq_zero
      intro i hi
      rw [ite_eq_right]
      intro j
      exact fail _ (actual_center_duration_pos f hk hi) j.2.2
    rw [z,ENNReal.ofReal_zero]
  have E (t : ℝ≥0∞) (fail : ∀ v : Fin ((2*k-1)+2*k)→ℝ,0<centerRead hk v→
      ENNReal.ofReal (centerRead hk v)≠t) : epochBoxSelected P h hk G m {t}=0 := by
    rw [epochBoxSelected,selectTime_apply hk G _ (measurableSet_singleton _),epochPacket,
      Measure.ofMeasurable_apply _ (symmetricBinGate_measurable hk mG
        ((measurableSet_singleton _).preimage ENNReal.measurable_ofReal))]
    simp only [hbox t _ fail,lintegral_zero]
  exact ⟨E 0 (fun _ p=>ENNReal.ofReal_ne_zero_iff.mpr p),E ∞ (fun _ _=>ENNReal.ofReal_ne_top)⟩

end
end U12B226
