/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B226.FiniteWeak
public import LeanPool.BinaryMovieApproximation.U12B216.DyadicWhole
public import LeanPool.BinaryMovieApproximation.U12B134.Proxy
public import LeanPool.BinaryMovieApproximation.U12B150.TwoProbe

/-! Real native rival selected submeasures and literal clock selected
laws at each mesh. The two scalar CP53 limits give two genuine
weak finite-measure limits, with the original boundary hypotheses. -/

@[expose] public section
namespace U12B226
open Set Filter MeasureTheory A62U12.Path
open A62U12.Ideal hiding Film
open U12B105 U12B134 U12B136 U12B143 U12B176 U12B182 U12B206 U12B209 U12B213 U12B216 U12B220 U12B223
open scoped ENNReal NNReal Topology
noncomputable section




section Proxy
variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Selected central-time measure of the oppositely colored rival path, normalized when the rate
is positive and zero otherwise. -/
def nativeSelected (C : Rival X) (Q : Measure (RegularPath X)) [IsProbabilityMeasure Q]
    (law : hiddenLaw (rivalSkeleton C) (Q.map Subtype.val)) (d : X → Bool) {k : ℕ}
    (hk : 0 < k) {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G) (q : ℝ) :
    FiniteMeasure ℝ≥0∞ :=
  if qp : 0 < q then
    selectedTimeFinite (Q.map (U12B213.colorFilm (opp d))) hk mG
      (actual_color_count_flux C (opp d) Q law).1 qp
  else 0

theorem nativeSelected_apply (C : Rival X) (Q : Measure (RegularPath X))
    [IsProbabilityMeasure Q] (law : hiddenLaw (rivalSkeleton C) (Q.map Subtype.val))
    (d : X → Bool) {k : ℕ} (hk : 0 < k) {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G)
    {q : ℝ} (qp : 0 < q) {D : Set ℝ≥0∞} (mD : MeasurableSet D) :
    (nativeSelected C Q law d hk mG q : Measure ℝ≥0∞) D =
      ENNReal.ofReal
        (observedBin (Q.map (U12B213.colorFilm (opp d))) hk G (ENNReal.ofReal ⁻¹' D) q) := by
  rw [nativeSelected, dite_eq_left qp]
  exact selectedTimeMeasure_apply _ hk mG mD (actual_color_count_flux C (opp d) Q law).1 qp

theorem zero_priced_mixture : pricedMixture (0 : FiniteMeasure ℝ≥0∞) 0 0 := by
  have H : (compactMixture 0 : Measure ℝ≥0∞) = 0 := by
    rw [← Measure.measure_univ_eq_zero, compactMixture_mass]
    simp
  unfold pricedMixture
  rw [H]
  constructor
  · simp
  change
    (0 : Measure ℝ≥0∞) ≤ 0 ∧
      U12B197.finiteLLR (0 : Measure ℝ≥0∞) 0 ∧ U12B197.logEntropy (0 : Measure ℝ≥0∞) 0 ≤ 0
  exact
    ⟨le_rfl, ⟨Measure.AbsolutelyContinuous.rfl, integrable_zero_measure⟩, by
      simp [U12B197.logEntropy]⟩

theorem actual_proxy_mixture_price (C : Rival X) (d : X → Bool) (P : Measure (ℝ → X))
    (Q : Measure (RegularPath X)) [IsProbabilityMeasure Q]
    (lp : hiddenLaw (rivalSkeleton C) P) {h : ℝ} (h0 : 0 < h)
    (lq : hiddenLaw (rivalSkeleton (retimedRival C h h0)) (Q.map Subtype.val)) (seed : X)
    {k : ℕ} (hk : 0 < k) {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G) :
    let q := seenRate P (opp d) h
    ∃ W : FiniteMeasure ℝ≥0∞,
      pricedMixture (nativeSelected (retimedRival C h h0) Q lq d hk mG q) W
        ((k : ℝ) * dissipation C / q) := by
  dsimp only
  let R := retimedRival C h h0
  let q := seenRate P (opp d) h
  have e : (∑ i : Inside d, entering R d i) = q := seenRate_native C d P lp h0
  have qn : 0 ≤ q := e ▸ Finset.sum_nonneg (fun _ _ => U12B161.entering_nonneg ..)
  by_cases qp : 0 < q
  · have rp : 0 < ∑ i : Inside d, entering R d i := e.symm ▸ qp
    obtain ⟨W, wm, dom, ac, ent⟩ := actual_native_compactTime_price R Q lq seed d hk mG rp
    have eq :
      nativeSelected R Q lq d hk mG q =
        selectedTimeFinite (Q.map (U12B213.colorFilm (opp d))) hk mG
          (actual_color_count_flux R (opp d) Q lq).1 rp := by
      unfold nativeSelected
      rw [dite_eq_left qp]
      apply Subtype.ext
      change
        selectedTimeMeasure _ hk G q =
          selectedTimeMeasure _ hk G (∑ i : Inside d, entering R d i)
      rw [e]
    change
      ∃ W, pricedMixture (nativeSelected R Q lq d hk mG q) W ((k : ℝ) * dissipation C / q)
    rw [eq]
    change
      U12B197.logEntropy _ _ ≤
        (k : ℝ) * dissipation R / (∑ i : Inside d, entering R d i) at ent
    have B :
      (k : ℝ) * dissipation R / (∑ i : Inside d, entering R d i) =
        (k : ℝ) * dissipation R / q :=
      by rw [e]
    exact
      ⟨W, wm, dom, ac,
        (ent.trans_eq B).trans
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (native_poisson_proxy_entropy_contracts C h0)
              (Nat.cast_nonneg k))
            qp.le)⟩
  · have z := le_antisymm (le_of_not_gt qp) qn
    change
      ∃ W, pricedMixture (nativeSelected R Q lq d hk mG q) W ((k : ℝ) * dissipation C / q)
    rw [nativeSelected, dite_eq_right qp, z, div_zero]
    exact ⟨0, zero_priced_mixture⟩

end Proxy

section Family
variable {S : ℕ → Type*}
variable [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, MeasurableSpace (S n)]
variable [∀ n, MeasurableSingletonClass (S n)]
variable (C : ∀ n, Rival (S n)) (d : ∀ n, S n → Bool) (seed : ∀ n, S n)
variable (P : ∀ n, Measure (ℝ → S n)) (Q : ∀ _j n, Measure (RegularPath (S n)))
variable [∀ n, IsProbabilityMeasure (P n)] [∀ j n, IsProbabilityMeasure (Q j n)]
variable (lp : ∀ n, hiddenLaw (rivalSkeleton (C n)) (P n))
variable (lq : ∀ j n, hiddenLaw (rivalSkeleton (retimedRival (C n) (mesh j) (mesh_pos j)))
  ((Q j n).map Subtype.val))
variable (V : Measure Film) [IsProbabilityMeasure V]
variable (wc : ∀ j, WordConverges (fun n => (P n).map (rivalGridWord (opp (d n)) (mesh j)))
  (V.map (sample (mesh j))))

include seed lp lq wc in
theorem native_epoch_boxes_monotone {k : ℕ} (hk : 0 < k) {G : Set (Fin (2 * k - 1) → ℝ)}
    (mG : MeasurableSet G) (j : ℕ) :
    Monotone (epochBoxSelected (V.map (sample (mesh j))) (mesh j) hk G) := by
  let N (n : ℕ) := (P n).map (rivalGridWord (opp (d n)) (mesh j))
  let M := V.map (sample (mesh j))
  let Vn (n : ℕ) := (Q j n).map (U12B213.colorFilm (opp (d n)))
  let _ : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff (sample_measurable _).aemeasurable).mpr
      inferInstance
  let _ (n : ℕ) : IsProbabilityMeasure (N n) :=
    (Measure.isProbabilityMeasure_map_iff (rivalGridWord_measurable _ _).aemeasurable).mpr
      inferInstance
  have fs (n : ℕ) :=
    (actual_native_proxy_mass (C n) (opp (d n)) (P n) (Q j n) (lp n) (mesh_pos j) (lq j n)).1
  apply epochBox_monotone_from_native M (mesh_pos j) hk mG Vn fs
  intro m D mD
  let H := symmetricBinGate hk G (ENNReal.ofReal ⁻¹' D)
  have mH := symmetricBinGate_measurable hk mG (mD.preimage ENNReal.measurable_ofReal)
  have e (n : ℕ) :
    boxedMean (Vn n) (2 * k - 1) (2 * k) m H =
      epochMean (N n) (mesh j) (2 * k - 1) (2 * k) m H :=
    actual_native_epoch_box (C n) (opp (d n)) (P n) (Q j n) (lp n) (mesh_pos j) (lq j n)
      (seed n) (2 * k - 1) (2 * k) m mH
  change
    Tendsto (fun n => boxedMean (Vn n) (2 * k - 1) (2 * k) m H) atTop
      (𝓝 (epochMean M (mesh j) (2 * k - 1) (2 * k) m H))
  simp_rw [e]
  exact epochMean_fixed N M (wc j) (mesh_pos j) _ _ m mH

include wc in
omit [∀ n : ℕ, DecidableEq (S n)] in
omit [∀ n : ℕ, Fintype (S n)] in
theorem observable_rate_limit [∀ n : ℕ, Finite (S n)] (j : ℕ) :
    Tendsto (fun n=>seenRate (P n) (opp (d n)) (mesh j)) atTop
      (𝓝 ((V.map (sample (mesh j))).real ingress/mesh j)) := by
  let _ (n : ℕ) : Fintype (S n) := Fintype.ofFinite (S n)
  let _ : IsProbabilityMeasure (V.map (sample (mesh j))) :=
    (Measure.isProbabilityMeasure_map_iff (sample_measurable _).aemeasurable).mpr inferInstance
  let _ (n : ℕ) : IsProbabilityMeasure ((P n).map (rivalGridWord (opp (d n)) (mesh j))) :=
    (Measure.isProbabilityMeasure_map_iff
      (rivalGridWord_measurable _ _).aemeasurable).mpr inferInstance
  exact (crossing_from_words _ _ (wc j)).div_const _

include seed lp lq wc in
theorem actual_native_weak_two_stage (st : lineStationary V) (fin : Integrable trueCount V)
    (rp : 0 < ∫ f, trueCount f ∂V) {k : ℕ} (hk : 0 < k)
    (proper : ∀ᵐ f ∂V, properPackets f (2 * k - 1) (2 * k)) {G : Set (Fin (2 * k - 1) → ℝ)}
    (mG : MeasurableSet G)
    (left : wholeMean V (2 * k - 1) (2 * k) (leftRead k ⁻¹' frontier G) = 0)
    (right : wholeMean V (2 * k - 1) (2 * k) (rightRead k ⁻¹' frontier G) = 0) :
    let W (j : ℕ) := V.map (sample (mesh j))
    let r (j : ℕ) := (W j).real ingress / mesh j
    let F (j n : ℕ) :=
      nativeSelected (retimedRival (C n) (mesh j) (mesh_pos j)) (Q j n) (lq j n) (d n) hk mG
        (seenRate (P n) (opp (d n)) (mesh j))
    ∃ M : ℕ → FiniteMeasure ℝ≥0∞,
      (∀ j, properCompact (M j)) ∧
        (∀ j, r j = 0 → M j = 0) ∧
          (∀ j, 0 < r j → Tendsto (F j) atTop (𝓝 (M j))) ∧
            Tendsto M atTop (𝓝 (selectedTimeFinite V hk mG fin rp)) := by
  dsimp only
  let W (j : ℕ) := V.map (sample (mesh j))
  let r (j : ℕ) := (W j).real ingress / mesh j
  let q (j n : ℕ) := seenRate (P n) (opp (d n)) (mesh j)
  let F (j n : ℕ) :=
    nativeSelected (retimedRival (C n) (mesh j) (mesh_pos j)) (Q j n) (lq j n) (d n) hk mG
      (q j n)
  let _ (j : ℕ) : IsProbabilityMeasure (W j) :=
    (Measure.isProbabilityMeasure_map_iff (sample_measurable _).aemeasurable).mpr
      inferInstance
  let stg (j : ℕ) : stationaryGrid (W j) := grid_stationary_of_line V st _
  let mo (j : ℕ) : Monotone (epochBoxSelected (W j) (mesh j) hk G) :=
    native_epoch_boxes_monotone C d seed P Q lp lq V wc hk mG j
  let M (j : ℕ) := wholeClockFinite (W j) (stg j) (mesh_pos j) hk mG (mo j)
  refine
    ⟨M, fun j => wholeClockFinite_proper (W j) (stg j) (mesh_pos j) hk mG (mo j), ?_, ?_, ?_⟩
  · intro j zero
    apply Subtype.ext
    ext D mD
    change (wholeClockFinite (W j) (stg j) (mesh_pos j) hk mG (mo j) : Measure ℝ≥0∞) D = 0
    rw [wholeClockFinite_apply (W j) (stg j) (mesh_pos j) hk mG (mo j) mD]
    change r j = 0 at zero
    have eq : (W j).real ingress / mesh j = 0 := zero
    simp [eq]
  · intro j rpos
    apply finite_weak_of_null_frontier (F j) (M j)
    intro D mD _
    let H := symmetricBinGate hk G (ENNReal.ofReal ⁻¹' D)
    have mH : MeasurableSet H :=
      symmetricBinGate_measurable hk mG (mD.preimage ENNReal.measurable_ofReal)
    have wp : 0 < (W j).real ingress := (div_pos_iff_of_pos_right (mesh_pos j)).mp rpos
    have Ex :=
      (native_family_whole_fixed_step C (fun n => opp (d n)) seed P (Q j) lp (mesh_pos j)
              (lq j) (W j) (stg j) (wc j) (2 * k - 1) (2 * k) mH).2.1
        wp
    have rate := observable_rate_limit d P V wc j
    have yes := rate.eventually (Ioi_mem_nhds rpos)
    have lim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp Ex
    change
      Tendsto (fun n => (F j n : Measure ℝ≥0∞) D) atTop
        (𝓝 ((wholeClockFinite (W j) (stg j) (mesh_pos j) hk mG (mo j) : Measure ℝ≥0∞) D))
    rw [wholeClockFinite_apply (W j) (stg j) (mesh_pos j) hk mG (mo j) mD]
    refine lim.congr' ?_
    filter_upwards [yes] with n qp
    exact (nativeSelected_apply _ _ _ _ hk mG qp mD).symm
  · apply finite_weak_of_null_frontier M (selectedTimeFinite V hk mG fin rp)
    intro D mD no
    let H := symmetricBinGate hk G (ENNReal.ofReal ⁻¹' D)
    have mH : MeasurableSet H :=
      symmetricBinGate_measurable hk mG (mD.preimage ENNReal.measurable_ofReal)
    have null := selected_boundary_weak_test V hk mG fin rp left right no
    have T :=
      native_family_whole_two_stage C (fun n => opp (d n)) seed P Q lp lq V st fin wc
        (2 * k - 1) (2 * k) proper mH null
    have lim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((T.2.2.2 rp).2)
    change
      Tendsto (fun j => (M j : Measure ℝ≥0∞) D) atTop
        (𝓝 (selectedTimeMeasure V hk G (∫ f, trueCount f ∂V) D))
    rw [selectedTimeMeasure_apply V hk mG mD fin rp]
    apply lim.congr
    intro j
    exact (wholeClockFinite_apply (W j) (stg j) (mesh_pos j) hk mG (mo j) mD).symm

end Family
end
end U12B226
