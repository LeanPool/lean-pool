/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B226.LiteralBoxMeasure
public import Mathlib.MeasureTheory.Measure.Sub

/-! Increasing literal epoch-box measures produce a genuine whole
fixed-mesh selected law, with exact all-measurable-set reads and
no atoms at the two compactification endpoints. -/

@[expose] public section
namespace U12B226
open Set Filter MeasureTheory U12B206 U12B209 U12B213 U12B216 U12B220 U12B223
open scoped ENNReal NNReal Topology
noncomputable section




open scoped Classical in
/-- Initial measure followed by successive differences of a measure sequence. -/
def measureIncrement {E : Type*} [MeasurableSpace E] (M : ℕ → Measure E) : ℕ→Measure E
  | 0 => M 0
  | n+1 => M (n+1)-M n

open scoped Classical in
theorem increments_partial_sum {E : Type*} [MeasurableSpace E] (M : ℕ → Measure E)
    [∀ n, IsFiniteMeasure (M n)] (mono : Monotone M) (n : ℕ) :
    (∑ i∈Finset.range (n+1),measureIncrement M i)=M n := by
  induction n with
  | zero => simp [measureIncrement]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,measureIncrement,add_comm,
      Measure.sub_add_cancel_of_le (mono (Nat.le_succ n))]

open scoped Classical in
/-- Construct the limit of an increasing measure sequence as the sum of its increments. -/
def measureIncreasingLimit {E : Type*} [MeasurableSpace E] (M : ℕ → Measure E) : Measure E :=
  Measure.sum (measureIncrement M)

open scoped Classical in
theorem measureIncreasingLimit_apply {E : Type*} [MeasurableSpace E] (M : ℕ → Measure E)
    [∀ n, IsFiniteMeasure (M n)] (mono : Monotone M) {D : Set E} (mD : MeasurableSet D) :
    measureIncreasingLimit M D=⨆ n,M n D := by
  rw [measureIncreasingLimit,Measure.sum_apply _ mD,ENNReal.tsum_eq_iSup_nat]
  have sums (n : ℕ) : (∑ i∈Finset.range (n+1),measureIncrement M i D)=M n D := by
    rw [←_root_.sum_apply,increments_partial_sum M mono n]
  apply le_antisymm
  · apply iSup_le
    intro n
    cases n with
    | zero => simp
    | succ n => rw [sums];exact le_iSup (fun n=>M n D) n
  · apply iSup_le
    intro n
    rw [←sums n]
    exact le_iSup (fun n=>∑ i∈Finset.range n,measureIncrement M i D) (n+1)

open scoped Classical in
theorem epoch_box_upper (P : Measure GridWord) [IsProbabilityMeasure P] (st : stationaryGrid P)
    {h : ℝ} (hp : 0 < h) (l r m : ℕ) {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G) :
    epochMean P h l r m G≤P.real ingress/h := by
  have b := (completed_expectation_sandwich P st (horizon_pos m) hp m ((m:ℝ)+1) 0 l r).2 G mG
  rw [one_unit_clock_band hp m] at b
  simpa only [epochMean,div_eq_mul_inv,one_mul] using b

open scoped Classical in
theorem epochBox_monotone_from_native (P : Measure GridWord) [IsProbabilityMeasure P]
    {h : ℝ} (hp : 0 < h) {k : ℕ} (hk : 0 < k) {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G)
    (V : ℕ → Measure Film) (fin : ∀ n, Integrable trueCount (V n))
    (conv : ∀ m D, MeasurableSet D →
      Tendsto (fun n => boxedMean (V n) (2 * k - 1) (2 * k) m (symmetricBinGate hk G
        (ENNReal.ofReal ⁻¹' D)))
        atTop (𝓝 (epochMean P h (2 * k - 1) (2 * k) m (symmetricBinGate hk G
          (ENNReal.ofReal ⁻¹' D))))) :
    Monotone (epochBoxSelected P h hk G) := by
  intro m n hmn
  apply Measure.le_iff.mpr
  intro D mD
  rw [epochBoxSelected_apply P hp hk mG m mD,epochBoxSelected_apply P hp hk mG n mD]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_tendsto_of_tendsto (conv m D mD) (conv n D mD) (Eventually.of_forall (fun i=>
    boxedMean_increasing (V i) (fin i) (2*k-1) (2*k)
      (symmetricBinGate_measurable hk mG (mD.preimage ENNReal.measurable_ofReal)) hmn))

open scoped Classical in
/-- Whole-window clock law obtained by accumulating the increasing finite-box selected measures. -/
def wholeClockRaw (P : Measure GridWord) (h : ℝ) {k : ℕ} (hk : 0 < k)
    (G : Set (Fin (2 * k - 1) → ℝ)) : Measure ℝ≥0∞ :=
  measureIncreasingLimit (epochBoxSelected P h hk G)

open scoped Classical in
theorem wholeClockRaw_apply (P : Measure GridWord) [IsProbabilityMeasure P] (st : stationaryGrid P)
    {h : ℝ} (hp : 0 < h) {k : ℕ} (hk : 0 < k) {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G)
    (mon : Monotone (epochBoxSelected P h hk G)) {D : Set ℝ≥0∞} (mD : MeasurableSet D) :
    wholeClockRaw P h hk G D=ENNReal.ofReal
      (⨆ m : ℕ,epochMean P h (2*k-1) (2*k) m (symmetricBinGate hk G (ENNReal.ofReal ⁻¹' D))) := by
  let _ (m : ℕ) : IsFiniteMeasure (epochBoxSelected P h hk G m) :=
      epochBoxSelected_finite P hp hk mG m
  unfold wholeClockRaw
  rw [measureIncreasingLimit_apply _ mon mD]
  simp_rw [epochBoxSelected_apply P hp hk mG _ mD]
  let U (m : ℕ) := epochMean P h (2*k-1) (2*k) m (symmetricBinGate hk G (ENNReal.ofReal ⁻¹' D))
  have mN (m : ℕ) : 0≤U m := integral_nonneg (fun _=>Nat.cast_nonneg _)
  have uM : Monotone U := by
    intro a b le
    have t := Measure.le_iff.mp (mon le) D mD
    rw [epochBoxSelected_apply P hp hk mG a mD,epochBoxSelected_apply P hp hk mG b mD] at t
    exact (ENNReal.ofReal_le_ofReal_iff (mN b)).mp t
  have bd : BddAbove (range U) := by
    refine ⟨P.real ingress/h,?_⟩
    rintro _ ⟨m,rfl⟩
    exact epoch_box_upper P st hp _ _ m (symmetricBinGate_measurable hk mG
      (mD.preimage ENNReal.measurable_ofReal))
  have e := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_atTop_ciSup uM bd))
  exact tendsto_nhds_unique (tendsto_atTop_iSup (fun a b le=>ENNReal.ofReal_le_ofReal (uM le))) e

open scoped Classical in
/-- Finite whole-window selected law normalized by the observed grid ingress rate. -/
def wholeClockFinite (P : Measure GridWord) [IsProbabilityMeasure P] (st : stationaryGrid P)
    {h : ℝ} (hp : 0 < h) {k : ℕ} (hk : 0 < k) {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G)
    (mon : Monotone (epochBoxSelected P h hk G)) : FiniteMeasure ℝ≥0∞ :=
  ⟨ENNReal.ofReal (P.real ingress/h)⁻¹ • wholeClockRaw P h hk G,⟨by
    rw [_root_.smul_apply,smul_eq_mul,wholeClockRaw_apply P st hp hk mG mon MeasurableSet.univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩⟩

open scoped Classical in
theorem wholeClockFinite_apply (P : Measure GridWord) [IsProbabilityMeasure P] (st :
    stationaryGrid P)
    {h : ℝ} (hp : 0 < h) {k : ℕ} (hk : 0 < k) {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G)
    (mon : Monotone (epochBoxSelected P h hk G)) {D : Set ℝ≥0∞} (mD : MeasurableSet D) :
    (wholeClockFinite P st hp hk mG mon:Measure ℝ≥0∞) D=
      ENNReal.ofReal ((⨆ m : ℕ,epochMean P h (2*k-1) (2*k) m (symmetricBinGate hk G
        (ENNReal.ofReal ⁻¹' D)))/
        (P.real ingress/h)) := by
  change (ENNReal.ofReal (P.real ingress/h)⁻¹ • wholeClockRaw P h hk G) D=_
  have qr : 0≤(P.real ingress/h)⁻¹ := inv_nonneg.mpr (div_nonneg ENNReal.toReal_nonneg hp.le)
  rw [_root_.smul_apply,smul_eq_mul,wholeClockRaw_apply P st hp hk mG mon mD,
    ←ENNReal.ofReal_mul qr]
  congr 1
  ring

open scoped Classical in
theorem wholeClockFinite_proper (P : Measure GridWord) [IsProbabilityMeasure P] (st :
    stationaryGrid P)
    {h : ℝ} (hp : 0 < h) {k : ℕ} (hk : 0 < k) {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G)
    (mon : Monotone (epochBoxSelected P h hk G)) :
    properCompact (wholeClockFinite P st hp hk mG mon) := by
  let _ (m : ℕ) : IsFiniteMeasure (epochBoxSelected P h hk G m) :=
      epochBoxSelected_finite P hp hk mG m
  have Z (D : Set ℝ≥0∞) (mD : MeasurableSet D) (z : ∀ m,epochBoxSelected P h hk G m D=0) :
      (wholeClockFinite P st hp hk mG mon:Measure ℝ≥0∞) D=0 := by
    change (ENNReal.ofReal (P.real ingress/h)⁻¹ • wholeClockRaw P h hk G) D=0
    rw [_root_.smul_apply,smul_eq_mul,wholeClockRaw,measureIncreasingLimit_apply _ mon mD]
    simp only [z,iSup_const,mul_zero]
  exact ⟨Z _ (measurableSet_singleton _) (fun m=>(epochBoxSelected_proper P h hk mG m).1),
    Z _ (measurableSet_singleton _) (fun m=>(epochBoxSelected_proper P h hk mG m).2)⟩

end
end U12B226
