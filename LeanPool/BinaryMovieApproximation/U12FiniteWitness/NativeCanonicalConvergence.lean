/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12FiniteWitness.NativeGate
public import LeanPool.BinaryMovieApproximation.U12B321.ClippedTests
public import LeanPool.BinaryMovieApproximation.U12B303.Clock

/-! Actual calibrated same wordMachine tiers converge to the very regular
ideal target used by CP66 in canonical local-J1 Borel weak laws. -/

@[expose] public section
noncomputable section


namespace U12FiniteWitness
open MeasureTheory Set Filter
open A62U12.Path A62U12.Physical
open scoped ENNReal NNReal Topology

local notation "Film" => U12B206.Film
/-- Use the native path metric when comparing Boolean films. -/
local instance : MetricSpace Film := U12B229.nativeMetric
/-- Use the topology induced by the native film metric. -/
local instance : TopologicalSpace Film := U12B229.nativeTopology
local instance : OpensMeasurableSpace Film := ⟨U12B232.borel_le_coordinate⟩
/-- Equip native Borel film laws with their weak topology. -/
local instance : TopologicalSpace U12B229.NativeBorelProbability := U12B229.borelWeakTopology
/-- Equip coordinate-measurable film laws with the coordinate weak topology. -/
local instance : TopologicalSpace (ProbabilityMeasure Film) := U12B232.coordinateWeakTopology
local notation "tv" => A62U12.Ideal.eventTV

private theorem abs_real_event {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {δ : ℝ≥0∞} (d : δ ≠ ⊤)
    (h : tv P Q ≤ δ) (E : Set X) (mE : MeasurableSet E) :
    |P.real E-Q.real E|≤δ.toReal := by
  obtain ⟨p,q⟩ := (A62U12.Ideal.eventTV_le ..).mp h E mE
  have lr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top Q _,d⟩) p
  have rl := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _,d⟩) q
  rw [ENNReal.toReal_add (measure_ne_top Q _) d] at lr
  rw [ENNReal.toReal_add (measure_ne_top P _) d] at rl
  exact abs_le.mpr ⟨by change -δ.toReal ≤ (P E).toReal-(Q E).toReal; linarith,
    by change (P E).toReal-(Q E).toReal≤δ.toReal; linarith⟩

private theorem tv_le_one {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tv P Q≤1 := by
  apply (A62U12.Ideal.eventTV_le ..).mpr
  intro E _
  exact ⟨(prob_le_one (μ:=P)).trans (le_add_self),
    (prob_le_one (μ:=Q)).trans (le_add_self)⟩

private def observedWindow (a T : ℝ) (f : Film) : Icc 0 T → Bool :=
  readWindow id a T f.val

private theorem observedWindow_meas (a T : ℝ) : Measurable (observedWindow a T) :=
  (readWindow_meas ..).comp measurable_subtype_coe

private def extendShift (a b : ℝ) (h : a ≤ b) (f : Icc 0 (b - a) → Bool) : ℝ→Bool :=
  translatePath (-a) (U12B213.extendWindow (b-a) (sub_nonneg.mpr h) f)

private theorem extendShift_meas (a b : ℝ) (h : a ≤ b) : Measurable (extendShift a b h) :=
  (translate_meas _).comp (U12B213.extendWindow_measurable _ _)

private theorem clamp_eq (a b : ℝ) (h : a ≤ b) :
    (Subtype.val : Film → ℝ→Bool) ∘ U12B321.physicalClamp a b h =
      extendShift a b h ∘ observedWindow a (b-a) := rfl

/-- Reuse the same actual translated, endpoint-clamped window law, not
regularization of an arbitrary field or a separately chosen grid movie. -/
private theorem clamped_tv (P Q : Measure Film) (a b : ℝ) (h : a ≤ b)
    {δ : ℝ≥0∞} (near : tv (P.map (observedWindow a (b - a))) (Q.map (observedWindow a (b - a))) ≤
        δ) :
    tv (P.map (U12B321.physicalClamp a b h)) (Q.map (U12B321.physicalClamp a b h)) ≤ δ := by
  apply (A62U12.Ideal.eventTV_le ..).mpr
  intro E mE
  obtain ⟨E',mE',rfl⟩ := mE
  have mS : MeasurableSet (extendShift a b h ⁻¹' E') := (extendShift_meas a b h) mE'
  have same (M : Measure Film) :
      M.map (U12B321.physicalClamp a b h) (Subtype.val ⁻¹' E') =
        M.map (observedWindow a (b-a)) (extendShift a b h ⁻¹' E') := by
    rw [Measure.map_apply (U12B321.physical_clamp_meas a b h) (measurable_subtype_coe mE'),
      Measure.map_apply (observedWindow_meas ..) mS]
    congr 1
  rw [same P,same Q]
  exact (A62U12.Ideal.eventTV_le ..).mp near _ mS

private theorem bounded_int (μ : Measure Film) [IsProbabilityMeasure μ]
    (f : Film → ℝ) (mf : Measurable f) {B : ℝ} (bd : ∀ x, |f x| ≤ B) :
    Integrable f μ :=
  Integrable.mono' (integrable_const B) mf.aestronglyMeasurable
    (Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using bd x))

private theorem clamp_error (μ : Measure Film) [IsProbabilityMeasure μ]
    {a b d : ℝ} (ab : a ≤ b) (d0 : 0 ≤ d) (tail : ∀ t ∉ Icc a b, U12B229.weight t ≤ d)
    {B : ℝ} (g : Film → ℝ) {L : ℝ≥0} (lg : LipschitzWith L g) (bd : ∀ f, |g f| ≤ B) :
    |(∫ f,g f ∂μ)-(∫ f,g (U12B321.physicalClamp a b ab f) ∂μ)|≤(L:ℝ)*d := by
  let D := U12B321.physicalClamp a b ab
  have mg := lg.continuous.measurable
  have p := bounded_int μ g mg bd
  have q := bounded_int μ (g ∘ D) (mg.comp (U12B321.physical_clamp_meas a b ab)) (fun f=>bd (D f))
  have e : (∫ f,g f-g (D f) ∂μ)=(∫ f,g f ∂μ)-(∫ f,g (D f) ∂μ) := integral_sub p q
  rw [←e]
  apply abs_integral_le_integral_abs.trans
  have v (f : Film) : |g f-g (D f)|≤(L:ℝ)*d := by
    have z := (lg.dist_le_mul f (D f)).trans
      (mul_le_mul_of_nonneg_left (U12B321.clamp_metric_bound a b d ab d0 tail f)
        (NNReal.coe_nonneg _))
    simpa only [Real.dist_eq] using z
  exact (integral_mono (p.sub q).abs (integrable_const _) v).trans_eq (by simp)

/-- Genuine compact-window TV is sufficient for canonical local-J1 weak
convergence of laws already on the native regular carrier. Compact
endpoint clamps are uniformly near the identity in the CP58 metric. -/
private theorem tv_windows_to_localJ1 (P : ℕ → ProbabilityMeasure Film) (Q :
    ProbabilityMeasure Film)
    (near : ∀ a T : ℝ, 0≤T → Tendsto
      (fun n=>tv ((Q:Measure Film).map (observedWindow a T))
        ((P n:Measure Film).map (observedWindow a T))) atTop (𝓝 0)) :
    Tendsto P atTop (𝓝 Q) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro g gb gl
  obtain ⟨C,gC⟩ := gb
  obtain ⟨L,lg⟩ := gl
  let seed : Film := ⟨fun _=>false,fun t=>⟨⟨t+1,by linarith,fun _ _ _=>rfl⟩,t-1,by linarith,false,
    fun _ _ _=>rfl⟩⟩
  let B := |g seed|+|C|
  have B0 : 0≤B := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have bd (f : Film) : |g f|≤B := by
    have d := gC f seed
    rw [Real.dist_eq] at d
    have e := abs_add_le (g f-g seed) (g seed)
    rw [sub_add_cancel] at e
    unfold B
    linarith only [e,d,le_abs_self C]
  refine Metric.tendsto_nhds.mpr fun ε ep=>?_
  let δ := ε/(4*((L:ℝ)+1))
  have δp : 0<δ := div_pos ep (by positivity)
  obtain ⟨A,ha⟩:=eventually_atBot.mp (U12B229.weight_atBot.eventually (Iio_mem_nhds δp))
  obtain ⟨B',hb⟩:=eventually_atTop.mp (U12B229.weight_atTop.eventually (Iio_mem_nhds δp))
  let a := min A (-1)
  let b := max B' 1
  have ab : a<b := (min_le_right ..).trans_lt ((by norm_num : (-1:ℝ)<1).trans_le (le_max_right ..))
  have tail (t : ℝ) (ht : t∉Icc a b) : U12B229.weight t≤δ := by
    rcases not_and_or.mp ht with e|e
    · exact (ha t ((le_of_not_ge e).trans (min_le_left ..))).le
    · exact (hb t ((le_max_left ..).trans (le_of_not_ge e))).le
  let D := U12B321.physicalClamp a b ab.le
  have mD := U12B321.physical_clamp_meas a b ab.le
  let e (n : ℕ) := tv ((Q:Measure Film).map (observedWindow a (b-a)))
    ((P n:Measure Film).map (observedWindow a (b-a)))
  have re : Tendsto (fun n => (e n).toReal) atTop (𝓝 0) := by
    change Tendsto (ENNReal.toReal ∘ e) atTop (𝓝 0)
    have tr : Tendsto ENNReal.toReal (𝓝 (0:ℝ≥0∞)) (𝓝 ((0:ℝ≥0∞).toReal)) :=
      ENNReal.continuousAt_toReal ENNReal.zero_ne_top
    simpa only [ENNReal.toReal_zero] using tr.comp (near a (b-a) (sub_nonneg.mpr ab.le))
  have re' : Tendsto (fun n => 2*B*(e n).toReal) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=2*B)).mul re
  have tbound (n : ℕ) :
      |(∫ f,g (D f) ∂(P n:Measure Film))-(∫ f,g (D f) ∂(Q:Measure Film))|≤2*B*(e n).toReal := by
    let U := (Q:Measure Film).map D
    let V := (P n:Measure Film).map D
    have hu : IsProbabilityMeasure U := inferInstance
    have hv : IsProbabilityMeasure V := inferInstance
    have nt : e n ≠ ⊤ := by
      exact ((tv_le_one ((Q:Measure Film).map (observedWindow a (b-a)))
        ((P n:Measure Film).map (observedWindow a (b-a)))).trans_lt ENNReal.one_lt_top).ne
    have htv : tv U V ≤ e n := clamped_tv _ _ a b ab.le le_rfl
    have ev := abs_real_event U V nt htv
    have est := U12B321.event_tv_bounded_tests U V B0 ev g lg.continuous.measurable bd
    rw [←integral_map mD.aemeasurable lg.continuous.measurable.aestronglyMeasurable,
      ←integral_map mD.aemeasurable lg.continuous.measurable.aestronglyMeasurable,abs_sub_comm]
    exact est
  filter_upwards [re'.eventually (Iio_mem_nhds (show 0<ε/2 by positivity))] with n hn
  have u := clamp_error (P n:Measure Film) ab.le δp.le tail g lg bd
  have v := clamp_error (Q:Measure Film) ab.le δp.le tail g lg bd
  have hδ : (L:ℝ)*δ≤ε/4 := by
    have x := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (a:=(L:ℝ)) zero_le_one) δp.le
    refine x.trans_eq ?_
    dsimp [δ]
    field_simp
  change dist (∫ f,g f ∂(P n:Measure Film)) (∫ f,g f ∂(Q:Measure Film))<ε
  rw [Real.dist_eq]
  have p := abs_sub_le (∫ f,g f ∂(P n:Measure Film)) (∫ f,g
    (D f) ∂(P n:Measure Film)) (∫ f,g f ∂(Q:Measure Film))
  have q := abs_sub_le (∫ f,g (D f) ∂(P n:Measure Film)) (∫ f,g
    (D f) ∂(Q:Measure Film)) (∫ f,g f ∂(Q:Measure Film))
  rw [abs_sub_comm (∫ f,g (D f) ∂(Q:Measure Film)) _] at q
  exact (p.trans (add_le_add u (q.trans (add_le_add (tbound n) v)))).trans_lt (by linarith)

/-- Boolean film law induced by the tier’s coloring of the supplied hidden path law. -/
def nativeTierObservation {k : ℕ} {c : ℝ} {hc : Real.log (3 / 2) ≤ c}
    (T : NativeWordTier k c hc) (H : Measure (RegularPath
      (Site T.machine))) [IsProbabilityMeasure H] :
    ProbabilityMeasure Film :=
  U12B220.rawObservedProbability H T.color

/-- Preserve the identity of a supplied physical tier sequence while
transporting its literal whole-window TV to the exact CP66 topology. -/
theorem native_tier_window_tv_to_canonical (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    (T : ℕ → NativeWordTier k c hc)
    (H : ∀ j, Measure (RegularPath (Site (T j).machine)))
    (prob : ∀ j, IsProbabilityMeasure (H j))
    (tvseq : ∀ d W : ℝ, 0≤W → Tendsto (fun j =>
      A62U12.Ideal.eventTV ((A62U12.Ideal.idealFilm k c hc).map (readWindow id d W))
        ((H j).map (readWindow (T j).color d W ∘ Subtype.val))) atTop (𝓝 0)) :
    Tendsto (fun j => U12B232.liftCanonical (@nativeTierObservation k c hc (T j) (H j) (prob j)))
      atTop (𝓝 (U12B232.liftCanonical (⟨U12B303.idealPath k c hc,inferInstance⟩ :
        ProbabilityMeasure Film))) := by
  apply (U12B232.liftCanonical_weak ..).mpr
  apply tv_windows_to_localJ1
  intro a W hW
  have eq : (U12B303.idealPath k c hc).map (observedWindow a W) =
      (A62U12.Ideal.idealFilm k c hc).map (readWindow id a W) := by
    change (U12B303.idealPath k c hc).map (readWindow id a W ∘ Subtype.val) = _
    rw [←Measure.map_map (readWindow_meas ..) measurable_subtype_coe,U12B303.idealPath_coordinate]
  have eq' (j : ℕ) :
      ((H j).map (U12B213.colorFilm (T j).color)).map (observedWindow a W) =
      (H j).map (readWindow (T j).color a W ∘ Subtype.val) := by
    rw [Measure.map_map (observedWindow_meas ..) (U12B213.colorFilm_measurable _)]
    rfl
  change Tendsto (fun j => tv ((U12B303.idealPath k c hc).map (observedWindow a W))
    (((H j).map (U12B213.colorFilm (T j).color)).map (observedWindow a W))) atTop (𝓝 0)
  simp_rw [eq,eq']
  exact tvseq a W hW

/-- The same actual finite calibrated witness sequence is a sequence
of canonical Borel local-J1 observation laws tending to the identical
ideal suspension tested by CP66. No finite CTMC from the dyadic-grid
construction is used. -/
theorem native_same_witness_canonical_convergence (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) :
    ∃ T : ℕ → NativeWordTier k c hc,
      ∃ H : ∀ j, Measure (RegularPath (Site (T j).machine)),
        ∃ prob : ∀ j, IsProbabilityMeasure (H j),
          (∀ j,hiddenLaw (physicalSkeleton (T j).machine (T j).mass_one) ((H j).map Subtype.val)) ∧
          (∀ j d,(H j).map (timeShift d)=H j) ∧
          (∀ j,
            (((H j).map Subtype.val).map (fun f t => (T j).color
              (f t))).map A62U12.Ideal.backwards =
            ((H j).map Subtype.val).map (fun f t => (T j).color (f t))) ∧
          Tendsto (fun j => U12B232.liftCanonical (@nativeTierObservation k c hc (T j) (H j)
            (prob j)))
            atTop (𝓝 (U12B232.liftCanonical (⟨U12B303.idealPath k c hc,inferInstance⟩ :
              ProbabilityMeasure Film))) := by
  obtain ⟨T,H,prob,law,stat,rev,tvseq⟩ := native_same_witness_window_sequence k c hc
  refine ⟨T,H,prob,law,stat,rev,?_⟩
  exact native_tier_window_tv_to_canonical k c hc T H prob tvseq

end U12FiniteWitness
