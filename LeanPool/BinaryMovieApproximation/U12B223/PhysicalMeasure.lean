/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B223.PricedMixture
public import LeanPool.BinaryMovieApproximation.U12B220.GateBoundary

/-! The actual wholly observed physical selected Palm submeasure.
At a fixed film only finitely many oriented unit crossings can be
counted. The unselected boxes stabilize, and hence every gate
stabilizes in that same box. This yields a genuine count measure,
not a collection of unrelated scalar retiming limits. -/

@[expose] public section
namespace U12B223
open Set Filter MeasureTheory U12B206 U12B209 U12B216 U12B220
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section




theorem box_univ_card (f : Film) (l r m : ℕ) :
    nativeMarks (boxLo m) (boxHi m) l r univ f=(physicalCenters (boxLo m)
      (boxHi m) l r f).card := by
  simp [nativeMarks]

theorem all_packets_eventually_stable (f : Film) (l r : ℕ) :
    ∃ m : ℕ,∀ n : ℕ,m≤n→nativeMarks (boxLo n) (boxHi n) l r univ f=
      nativeMarks (boxLo m) (boxHi m) l r univ f := by
  classical
  let card (m : ℕ) := (physicalCenters (boxLo m) (boxHi m) l r f).card
  let cap := (upJumps f 0 1).ncard
  have H (m : ℕ) : card m≤cap := by
    have b := (nativeMarks_bounded (boxLo m) (boxHi m) l r univ f).2
    rw [box_univ_card] at b
    change (card m:ℝ)≤(cap:ℝ) at b
    exact_mod_cast b
  let S := (Finset.range (cap+1)).filter (fun n=>n∈range card)
  have Mi (m : ℕ) : card m∈S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (H m)),mem_range_self m⟩
  have ne : S.Nonempty := ⟨card 0,Mi 0⟩
  obtain ⟨m,hm⟩:=(Finset.mem_filter.mp (Finset.max'_mem S ne)).2
  refine ⟨m,fun n h=>?_⟩
  have hn : card n≤card m := hm ▸ Finset.le_max' S (card n) (Mi n)
  have le := box_native_monotone l r univ f h
  rw [box_univ_card,box_univ_card]
  exact le_antisymm (by exact_mod_cast hn) (by simpa only [box_univ_card] using le)

/-- Choose a box size after which all of this film's packet counts stabilize. -/
def stableBox (f : Film) (l r : ℕ) : ℕ := Classical.choose (all_packets_eventually_stable f l r)

theorem stableBox_exact (f : Film) (l r : ℕ) (G : Set (Fin (l + r) → ℝ)) :
    nativeMarks (boxLo (stableBox f l r)) (boxHi
      (stableBox f l r)) l r G f=fullNativeMarks l r G f := by
  let m := stableBox f l r
  have E : ∀ᶠ n in atTop,nativeMarks (boxLo n) (boxHi n) l r G f=nativeMarks (boxLo m) (boxHi
    m) l r G f := by
    refine eventually_atTop.mpr ⟨m,fun n hn=>?_⟩
    have q := Classical.choose_spec (all_packets_eventually_stable f l r) n hn
    change nativeMarks (boxLo n) (boxHi n) l r univ f=nativeMarks (boxLo m) (boxHi
      m) l r univ f at q
    have a := native_box_add_complement (boxLo m) (boxHi m) l r G f
    have b := native_box_add_complement (boxLo n) (boxHi n) l r G f
    have u := box_native_monotone l r G f hn
    have v := box_native_monotone l r Gᶜ f hn
    linarith
  exact tendsto_nhds_unique ((tendsto_const_nhds (f:=atTop)).congr' (E.mono (fun _ e=>e.symm)))
    (physical_exhaustion l r G f)

/-- Place a unit atom at each duration vector read from physical centers in a stable box. -/
def packetReadMeasure (f : Film) (l r : ℕ) : Measure (Fin (l+r)→ℝ) :=
  let m := stableBox f l r
  let a := boxLo m
  let b := boxHi m
  ∑ i∈physicalCenters a b l r f,Measure.dirac (blockDurations (physicalBlock a b l r i f))

theorem packetReadMeasure_apply (f : Film) (l r : ℕ) {G : Set (Fin (l + r) → ℝ)} (mG :
    MeasurableSet G) :
    packetReadMeasure f l r G=ENNReal.ofReal (fullNativeMarks l r G f) := by
  classical
  rw [←stableBox_exact f l r G]
  unfold packetReadMeasure nativeMarks
  rw [_root_.sum_apply,ENNReal.ofReal_sum_of_nonneg (fun _ _=>by split <;> norm_num)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.dirac_apply' _ mG,Set.indicator_apply]
  split <;> simp_all

/-- Average the film's atomic packet-duration measure under the film law. -/
def stationaryPacketMeasure (V : Measure Film) (l r : ℕ) : Measure (Fin (l+r)→ℝ) :=
  Measure.ofMeasurable (fun G _=>∫⁻ f,packetReadMeasure f l r G ∂V)
    (by simp) (fun family meas dis=>by
      simp_rw [measure_iUnion dis meas]
      rw [lintegral_tsum (fun n=>?_)]
      simp_rw [packetReadMeasure_apply _ _ _ (meas n)]
      exact (ENNReal.measurable_ofReal.comp (fullNativeMarks_measurable l r (meas n))).aemeasurable)

theorem stationaryPacketMeasure_apply (V : Measure Film) (l r : ℕ) {G : Set (Fin (l + r) → ℝ)}
    (mG : MeasurableSet G) (fin : Integrable trueCount V) :
    stationaryPacketMeasure V l r G=ENNReal.ofReal (wholeMean V l r G) := by
  rw [stationaryPacketMeasure,Measure.ofMeasurable_apply _ mG]
  simp_rw [packetReadMeasure_apply _ l r mG]
  rw [←ofReal_integral_eq_lintegral_ofReal (whole_integrable V fin l r mG)
    (Eventually.of_forall (fun f=>(fullNativeMarks_bounds l r G f).1))]
  rfl

/-- Restrict packets by the symmetric flank test, read the central time, and normalize by the
ingress rate. -/
def selectedTimeMeasure (V : Measure Film) {k : ℕ} (hk : 0 < k)
    (G : Set (Fin (2 * k - 1) → ℝ)) (rate : ℝ) : Measure ℝ≥0∞ :=
  ENNReal.ofReal rate⁻¹ •
    ((stationaryPacketMeasure V (2 * k - 1) (2 * k)).restrict
          (symmetricBinGate hk G univ)).map
      (ENNReal.ofReal ∘ centerRead hk)

theorem selectedTimeMeasure_apply (V : Measure Film) {k : ℕ} (hk : 0 < k)
    {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G) {D : Set ℝ≥0∞}
    (mD : MeasurableSet D) (fin : Integrable trueCount V) {rate : ℝ} (pos : 0 < rate) :
    selectedTimeMeasure V hk G rate D =
      ENNReal.ofReal (observedBin V hk G (ENNReal.ofReal ⁻¹' D) rate) := by
  have M : Measurable (ENNReal.ofReal ∘ centerRead hk) :=
    ENNReal.measurable_ofReal.comp (measurable_pi_apply _)
  have e :
    (ENNReal.ofReal ∘ centerRead hk) ⁻¹' D ∩ symmetricBinGate hk G univ =
      symmetricBinGate hk G (ENNReal.ofReal ⁻¹' D) := by
    ext y
    change
      (ENNReal.ofReal (centerRead hk y) ∈ D ∧
          leftRead k y ∈ G ∧ rightRead k y ∈ G ∧ centerRead hk y ∈ univ) ↔
        (leftRead k y ∈ G ∧ rightRead k y ∈ G ∧ ENNReal.ofReal (centerRead hk y) ∈ D)
    simp only [mem_univ, and_true]
    tauto
  unfold selectedTimeMeasure
  rw [_root_.smul_apply, smul_eq_mul, Measure.map_apply M mD, Measure.restrict_apply (M mD),
    e,
    stationaryPacketMeasure_apply _ _ _
      (symmetricBinGate_measurable hk mG (mD.preimage ENNReal.measurable_ofReal)) fin,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr pos.le)]
  unfold observedBin
  congr 1
  rw [div_eq_mul_inv, mul_comm]

/-- The selected central-time law packaged as a finite measure using integrability of the
ingress count. -/
def selectedTimeFinite (V : Measure Film) {k : ℕ} (hk : 0 < k) {G : Set (Fin (2 * k - 1) → ℝ)} (mG :
    MeasurableSet G)
    (fin : Integrable trueCount V) {rate : ℝ} (pos : 0 < rate) : FiniteMeasure ℝ≥0∞ :=
  ⟨selectedTimeMeasure V hk G rate,
    ⟨by rw [selectedTimeMeasure_apply V hk mG MeasurableSet.univ fin
        pos];exact ENNReal.ofReal_lt_top⟩⟩

theorem selectedTimeFinite_mass_le_one (V : Measure Film) {k : ℕ} (hk : 0 < k)
    {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G) (fin : Integrable trueCount V)
    (pos : 0 < ∫ f, trueCount f ∂V) : (selectedTimeFinite V hk mG fin pos).mass ≤ 1 := by
  apply ENNReal.coe_le_coe.mp
  change
    (↑(((selectedTimeFinite V hk mG fin pos : FiniteMeasure ℝ≥0∞) : Measure ℝ≥0∞)
              univ).toNNReal :
        ℝ≥0∞) ≤
      1
  rw [ENNReal.coe_toNNReal (measure_ne_top _ _)]
  change selectedTimeMeasure V hk G (∫ f, trueCount f ∂V) univ ≤ 1
  rw [selectedTimeMeasure_apply V hk mG MeasurableSet.univ fin pos]
  exact
    (ENNReal.ofReal_le_ofReal
          ((observedBin_bounds V fin hk mG
              (MeasurableSet.univ.preimage ENNReal.measurable_ofReal)).2)).trans_eq
      ENNReal.ofReal_one

theorem actual_center_duration_pos (f : Film) {k : ℕ} (hk : 0 < k) {a b : ℤ} {i : ℕ}
    (hi : i ∈ physicalCenters a b (2 * k - 1) (2 * k) f) :
    0 < centerRead hk (blockDurations (physicalBlock a b (2 * k - 1) (2 * k) i f)) := by
  obtain ⟨b0, b1, b2, _, _⟩ := Finset.mem_filter.mp hi
  have p := Finset.mem_range.mp b0
  have q : i + 1 < physicalN a b f := by omega
  let vs := physicalSort f a b
  have st :=
    List.pairwise_iff_getElem.mp (physicalSort_strict f a b) i (i + 1) p q
      (Nat.lt_succ_self _)
  have h : physicalAt a b i f < physicalAt a b (i + 1) f := by
    unfold physicalAt
    rw [List.getD_eq_getElem _ _ p, List.getD_eq_getElem _ _ q]
    exact st
  unfold centerRead blockDurations physicalBlock
  change
    0 <
      physicalAt a b (i - (2 * k - 1) + (2 * k - 1 + 1)) f -
        physicalAt a b (i - (2 * k - 1) + (2 * k - 1)) f
  rw [show i - (2 * k - 1) + (2 * k - 1 + 1) = i + 1 by omega,
    show i - (2 * k - 1) + (2 * k - 1) = i by omega]
  exact sub_pos.mpr h

theorem selectedTime_measure_proper (V : Measure Film) {k : ℕ} (hk : 0 < k)
    {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G) (fin : Integrable trueCount V)
    {r : ℝ} (rp : 0 < r) : properCompact (selectedTimeFinite V hk mG fin rp) := by
  unfold properCompact
  constructor
  · have path (f : Film) :
      fullNativeMarks (2 * k - 1) (2 * k) (symmetricBinGate hk G (ENNReal.ofReal ⁻¹' {0})) f =
        0 := by
      rw [← stableBox_exact f]
      unfold nativeMarks
      apply Finset.sum_eq_zero
      intro i hi
      rw [ite_eq_right]
      intro H
      exact ENNReal.ofReal_ne_zero_iff.mpr (actual_center_duration_pos f hk hi) H.2.2
    change selectedTimeMeasure V hk G r {0} = 0
    rw [selectedTimeMeasure_apply V hk mG (measurableSet_singleton _) fin rp]
    simp [observedBin, wholeMean, path]
  · have path (f : Film) :
      fullNativeMarks (2 * k - 1) (2 * k) (symmetricBinGate hk G (ENNReal.ofReal ⁻¹' {∞})) f =
        0 := by
      rw [← stableBox_exact f]
      unfold nativeMarks
      apply Finset.sum_eq_zero
      intro i _
      rw [ite_eq_right]
      intro H
      exact ENNReal.ofReal_ne_top H.2.2
    change selectedTimeMeasure V hk G r {∞} = 0
    rw [selectedTimeMeasure_apply V hk mG (measurableSet_singleton _) fin rp]
    simp [observedBin, wholeMean, path]

section Actual
open A62U12.Path U12B182
open A62U12.Ideal hiding Film
variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The actual observed finite measure, not just an existential
measurable test chart, carries the finite native spectral/D0 price. -/
theorem actual_native_compactTime_price (C : Rival X) (P : Measure (RegularPath X))
    [IsProbabilityMeasure P] (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))
    (seed : X) (d : X → Bool) {k : ℕ} (hk : 0 < k) {G : Set (Fin (2 * k - 1) → ℝ)}
    (mG : MeasurableSet G) (rp : 0 < ∑ i : Inside d, entering C d i) :
    let r := ∑ i : Inside d, entering C d i
    let V := P.map (U12B213.colorFilm (opp d))
    let fin := (actual_color_count_flux C (opp d) P law).1
    ∃ W : FiniteMeasure ℝ≥0∞,
      pricedMixture (selectedTimeFinite V hk mG fin rp) W ((k : ℝ) * dissipation C / r) := by
  dsimp only
  let V := P.map (U12B213.colorFilm (opp d))
  let r := ∑ i : Inside d, entering C d i
  let fin := (actual_color_count_flux C (opp d) P law).1
  let A := selectedTimeFinite V hk mG fin rp
  obtain ⟨F, W, wm, chart, dom, price, budget⟩ :=
    native_selected_compact_witness C P law seed d hk mG rp
  have E : (A : Measure ℝ≥0∞) = (F : Measure ℝ≥0∞) := by
    ext D mD
    have h := selectedTimeMeasure_apply V hk mG mD fin rp
    change (A : Measure ℝ≥0∞) D = _ at h
    rw [h, ← chart D mD, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine ⟨W, wm, ?_⟩
  change (compactMixture W : Measure ℝ≥0∞) ≤ (A : Measure ℝ≥0∞) ∧ _
  rw [E]
  exact ⟨dom, price, (le_div_iff₀ rp).mpr (by simpa only [mul_comm] using budget)⟩

end Actual
end
end U12B223
