/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B321.EpochMatch
public import LeanPool.BinaryMovieApproximation.U12B321.ClippedTests
public import LeanPool.BinaryMovieApproximation.U12B308.OneDigitLimit

/-! Actual whole-line weak approximation in the original canonical local
J1 topology. Clock retiming is controlled pathwise at visible jumps;
CP64 controls the different refreshed chain on that same clock. -/

@[expose] public section
namespace U12B321
open Set Filter Function MeasureTheory A62U12.Path
  U12B136 U12B143 U12B176 U12B206 U12B213 U12B229 U12B232 U12B303 U12B316 U12B320
open A62U12.Ideal (Epochs epochLaw rivalSkeleton)
open scoped Topology NNReal ENNReal
noncomputable section



/-- Equip Boolean films locally with the native metric for comparing approximants. -/
local instance : MetricSpace Film := nativeMetric
/-- Equip Boolean films locally with the native topology for comparing approximants. -/
local instance : TopologicalSpace Film := nativeTopology
local instance : OpensMeasurableSpace Film := ⟨borel_le_coordinate⟩
/-- Use the coordinate weak topology for probability measures on films. -/
local instance : TopologicalSpace (ProbabilityMeasure Film) := coordinateWeakTopology

private theorem bounded_integrable {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsFiniteMeasure μ]
    {F : S → ℝ} (mF : Measurable F) {B : ℝ} (bd : ∀ x, |F x| ≤ B) : Integrable F μ :=
  Integrable.mono' (integrable_const B) mF.aestronglyMeasurable
    (Eventually.of_forall fun x=>by simpa only [Real.norm_eq_abs] using bd x)

private theorem approximation_step_zero : Tendsto approximationStep atTop (𝓝 0) :=
  mesh_lim.comp (tendsto_add_atTop_nat 1)

private def physicalTest (a T : ℝ) (T0 : 0 ≤ T) (g : Film → ℝ) (f : Film) :=
  g (timeShift (-a) (clipRegular T T0 f))

private def epochTest (a T h : ℝ) (g : Film → ℝ) (z : Film × Epochs) :=
  g (timeShift (-a) (playbackLine T (sample h z.1,z.2)))

private theorem physical_test_meas (a T : ℝ) (T0 : 0 ≤ T) {g : Film → ℝ} (mg : Measurable g) :
    Measurable (physicalTest a T T0 g) :=
  mg.comp ((timeShift_meas _).comp (clipRegular_measurable _ _))

private theorem epoch_test_meas (a T h : ℝ) {g : Film → ℝ} (mg : Measurable g) :
    Measurable (epochTest a T h g) :=
  mg.comp ((timeShift_meas _).comp ((playbackLine_measurable _).comp
    ((sample_measurable h).prodMap measurable_id)))

private theorem same_clamp_epochs {T : ℝ} (T0 : 0 ≤ T) (p : GridWord × Epochs)
    (g : strictEpochs T p.2) : clipRegular T T0 (playbackLine T p)=playbackLine T p := by
  apply Subtype.ext
  exact (playback_window_extends T0 p g).symm

private theorem section_error_zero (a : ℝ) {T : ℝ} (T0 : 0 < T) {B : ℝ} (B0 : 0 ≤ B)
    (g : Film → ℝ) {L : ℝ≥0} (lg : LipschitzWith L g) (bd : ∀ f, |g f| ≤ B)
    (f : Film) (hf : f ∉ breakAt T) :
    Tendsto (fun j=>∫ ω,|epochTest a T (approximationStep j) g (f,ω)-physicalTest a T T0.le g f|
      ∂epochLaw (T/approximationStep j).toNNReal) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε ep=>?_
  let η := ε/(4*((L:ℝ)+1))
  have η0 : 0<η := div_pos ep (by positivity)
  obtain ⟨e,ep',matchMetric⟩:=shifted_clamp_window_metric a T0 η0
  obtain ⟨δ,δp,win⟩:=actual_epoch_window_match f T0 ep' hf
  have A : Tendsto (fun j=>2*B*(T*approximationStep j/δ^2)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div] using
      (tendsto_const_nhds.mul ((tendsto_const_nhds.mul approximation_step_zero).div_const (δ^2)) :
        Tendsto (fun j=>2*B*(T*approximationStep j/δ^2)) atTop (𝓝 (2*B*(T*0/δ^2))))
  filter_upwards [approximation_step_zero.eventually (Iio_mem_nhds δp),
    A.eventually (Iio_mem_nhds (show 0<ε/2 by positivity))] with j hj jerr
  let h := approximationStep j
  let ν := epochLaw (T/h).toNNReal
  let E : Set Epochs := {ω | δ<(clockSup T h ω).toReal}
  have mE : MeasurableSet E := measurableSet_lt measurable_const (clockSup_meas _ _).ennreal_toReal
  have h0 : 0<h := approximation_step_pos j
  have ev (ω : Epochs) : |epochTest a T h g (f,ω)-physicalTest a T T0.le g f|≤2*B := by
    exact (abs_sub _ _).trans (by unfold epochTest physicalTest; linarith [bd (timeShift (-a)
      (playbackLine T (sample h f,ω))),bd (timeShift (-a) (clipRegular T T0.le f))])
  have mX : Measurable (fun ω=>|epochTest a T h g (f,ω)-physicalTest a T T0.le g f|) := by
    apply continuous_abs.measurable.comp
    exact ((epoch_test_meas a T h lg.continuous.measurable).comp
      (measurable_prodMk_left (x:=f))).sub_const _
  have ei : Integrable (fun ω=>|epochTest a T h g (f,ω)-physicalTest a T T0.le g f|) ν :=
    bounded_integrable ν mX (fun ω=>by rw [abs_abs];exact ev ω)
  have bvol := ENNReal.toReal_mono ENNReal.ofReal_ne_top (clockSup_tail T0 h0 δp)
  have vb : ν.real E≤T*h/δ^2 := by
    simpa only [Measure.real,ENNReal.toReal_ofReal (div_nonneg (mul_nonneg T0.le h0.le)
      (sq_nonneg _))]
      using bvol
  have pbound : ∀ᵐ ω ∂ν, |epochTest a T h g (f,ω)-physicalTest a T T0.le g f|≤
      ε/4+E.indicator (fun _=>2*B) ω := by
    filter_upwards [strict_epoch_ae T0 (T/h).toNNReal] with ω good
    by_cases yes : ω∈E
    · rw [Set.indicator_of_mem yes]
      exact (ev ω).trans (le_add_of_nonneg_left (by positivity))
    · rw [Set.indicator_of_notMem yes,add_zero]
      have clock : ∀ s∈Icc 0 T, |(A62U12.Ideal.ticks T s ω:ℝ)*h-s|≤δ :=
        fun s hs=>(deviation_control T0.le h0.le ω s hs).trans (le_of_not_gt yes)
      have hm := matchMetric f (playbackLine T (sample h f,ω))
        (win h0 hj ω good clock)
      rw [same_clamp_epochs T0.le _ good] at hm
      have H := lg.dist_le_mul
        (timeShift (-a) (clipRegular T T0.le f))
        (timeShift (-a) (playbackLine T (sample h f,ω)))
      change dist (physicalTest a T T0.le g f) (epochTest a T h g (f,ω))≤_ at H
      rw [Real.dist_eq,abs_sub_comm] at H
      have u := H.trans (mul_le_mul_of_nonneg_left hm (NNReal.coe_nonneg _))
      apply u.trans
      have x : (L:ℝ)*η≤((L:ℝ)+1)*η :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) η0.le
      refine x.trans_eq ?_
      dsimp [η]
      field_simp
  have bound :=
    integral_mono_ae ei ((integrable_const (ε/4)).add ((integrable_const
      (2*B)).indicator mE)) pbound
  change (∫ ω,|epochTest a T h g (f,ω)-physicalTest a T T0.le g f| ∂ν)≤
    ∫ ω,ε/4+E.indicator (fun _=>2*B) ω ∂ν at bound
  rw [integral_add (integrable_const (ε/4)) ((integrable_const (2*B)).indicator mE),
    integral_indicator_const _ mE,integral_const,probReal_univ,one_smul,smul_eq_mul] at bound
  have z := mul_le_mul_of_nonneg_right vb (show 0≤2*B by positivity)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _=>abs_nonneg _)]
  linarith [jerr]

private theorem playback_test_limit (P : Measure Film) [IsProbabilityMeasure P] (st :
    lineStationary P)
    (a : ℝ) {T : ℝ} (T0 : 0 < T) {B : ℝ} (B0 : 0 ≤ B)
    (g : Film → ℝ) {L : ℝ≥0} (lg : LipschitzWith L g) (bd : ∀ f, |g f| ≤ B) :
    Tendsto (fun j=>∫ z,epochTest a T (approximationStep j) g z
      ∂P.prod (epochLaw (T/approximationStep j).toNNReal)) atTop
      (𝓝 (∫ f,physicalTest a T T0.le g f ∂P)) := by
  let ν (j : ℕ) := epochLaw (T/approximationStep j).toNNReal
  let X (j : ℕ) := epochTest a T (approximationStep j) g
  let Y := physicalTest a T T0.le g
  let Z (j : ℕ) (z : Film×Epochs) := |X j z-Y z.1|
  let G (j : ℕ) (f : Film) := ∫ ω,Z j (f,ω) ∂ν j
  have mg := lg.continuous.measurable
  have my : Measurable Y := physical_test_meas a T _ mg
  have mx (j : ℕ) : Measurable (X j) := epoch_test_meas a T _ mg
  have mz (j : ℕ) : Measurable (Z j) :=
    continuous_abs.measurable.comp ((mx j).sub (my.comp measurable_fst))
  have bz (j : ℕ) (z : Film×Epochs) : |Z j z|≤2*B := by
    rw [show |Z j z|=|X j z-Y z.1| by exact abs_abs _]
    exact (abs_sub _ _).trans ((add_le_add
      (bd (timeShift (-a) (playbackLine T (sample (approximationStep j) z.1,z.2))))
      (bd (timeShift (-a) (clipRegular T T0.le z.1)))).trans_eq (by ring))
  have lim : Tendsto (fun j=>∫ f,G j f ∂P) atTop (𝓝 (∫ _ : Film,(0:ℝ) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>2*B)
    · exact fun j=>(mz j).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · exact integrable_const _
    · intro j
      exact Eventually.of_forall fun f=>by
        have M : Measurable (fun ω=>Z j (f,ω)) :=
          (mz j).comp (measurable_prodMk_left (x:=f))
        have integr := bounded_integrable (ν j) M (fun ω=>bz j (f,ω))
        have small := integral_mono integr (integrable_const (2*B))
          (fun ω=>(le_abs_self _).trans (bz j (f,ω)))
        rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _=>abs_nonneg _)]
        simpa using small
    · have ae : ∀ᵐ f ∂P,f∉breakAt T := by
        rw [ae_iff]
        simp only [not_not]
        change P (breakAt T)=0
        exact stationary_no_fixed_break P st T
      filter_upwards [ae] with f hf
      exact section_error_zero a T0 B0 g lg bd f hf
  have limit : Tendsto (fun j=>∫ f,G j f ∂P) atTop (𝓝 0) := by simpa only [integral_zero] using lim
  have up (j : ℕ) : |(∫ z,X j z ∂P.prod (ν j))-(∫ f,Y f ∂P)|≤∫ f,G j f ∂P := by
    have e : (∫ z,Y z.1 ∂P.prod (ν j))=(∫ f,Y f ∂P) := by
      have p := integral_map measurable_fst.aemeasurable my.aestronglyMeasurable
        (μ:=P.prod (ν j))
      rw [Measure.map_fst_prod,measure_univ,one_smul] at p
      exact p.symm
    have W : (∫ z,X j z-Y z.1 ∂P.prod (ν j))=(∫ z,X j z ∂P.prod (ν j))-
      (∫ z,Y z.1 ∂P.prod (ν j)) :=
      integral_sub (bounded_integrable _ (mx j) (fun _=>bd _))
        (bounded_integrable _ (my.comp measurable_fst) (fun _=>bd _))
    rw [←e,←W]
    exact abs_integral_le_integral_abs.trans_eq (integral_prod _ (bounded_integrable _ (mz j)
      (bz j)))
  refine Metric.tendsto_nhds.mpr fun ε ep=>?_
  filter_upwards [limit.eventually (Iio_mem_nhds ep)] with j hj
  exact (up j).trans_lt hj

private theorem interval_law_stationary (μ : Measure Film) (st : lineStationary μ)
    {a b : ℝ} (ab : a ≤ b) :
    μ.map (physicalClamp a b ab)=
      (μ.map (clipRegular (b-a) (sub_nonneg.mpr ab))).map (timeShift (-a)) := by
  change μ.map (timeShift (-a) ∘ (clipRegular (b-a) (sub_nonneg.mpr ab) ∘ timeShift a))=_
  rw [←Measure.map_map (timeShift_meas _) ((clipRegular_measurable _ _).comp (timeShift_meas _)),
    ←Measure.map_map (clipRegular_measurable _ _) (timeShift_meas _),(st a).map_eq]

private theorem word_obs_stationary (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) (j : ℕ)
    (Q : Measure (RegularPath (ApproxWord k c hc j))) (st : ∀ t, Q.map (timeShift t) = Q) :
    lineStationary (Q.map (colorFilm (approxLabel k c hc j))) := by
  intro t
  let d := approxLabel k c hc j
  refine ⟨timeShift_meas _,?_⟩
  have comm : timeShift t ∘ colorFilm d=colorFilm d ∘ timeShift t := by
    funext f
    apply Subtype.ext
    rfl
  rw [Measure.map_map (timeShift_meas _) (colorFilm_measurable _),comm,
    ←Measure.map_map (colorFilm_measurable _) (timeShift_meas _),st]

/-- The actual binary observation law of the native finite path. -/
def dyadicVisibleProbability (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) (j : ℕ)
    (Q : Measure (RegularPath (ApproxWord k c hc j))) [IsProbabilityMeasure Q] :
    ProbabilityMeasure Film :=
  ⟨Q.map (colorFilm (approxLabel k c hc j)),
    (Measure.isProbabilityMeasure_map_iff (colorFilm_measurable _).aemeasurable).mpr inferInstance⟩

private theorem clipped_test_limit (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    (Q : ∀ j, Measure (RegularPath (ApproxWord k c hc j))) [∀ j, IsProbabilityMeasure (Q j)]
    (law : ∀ j, hiddenLaw (rivalSkeleton (approximatingRival k c hc j)) ((Q j).map Subtype.val))
    (st : ∀ j t, (Q j).map (timeShift t) = Q j)
    {a b : ℝ} (ab : a < b) {B : ℝ} (B0 : 0 ≤ B) (g : Film → ℝ)
    {L : ℝ≥0} (lg : LipschitzWith L g) (bd : ∀ f, |g f| ≤ B) :
    Tendsto (fun j=>∫ f,g (physicalClamp a b ab.le f) ∂(dyadicVisibleProbability k c hc j
      (Q j):Measure Film))
      atTop (𝓝 (∫ f,g (physicalClamp a b ab.le f) ∂idealPath k c hc)) := by
  let T := b-a
  have T0 : 0<T := sub_pos.mpr ab
  let V := idealPath k c hc
  let μ (j : ℕ) := (dyadicVisibleProbability k c hc j (Q j):Measure Film)
  let box (j : ℕ) := (μ j).map (clipRegular T T0.le)
  let h (j : ℕ) := approximationStep j
  let p (j : ℕ) := epochLaw (T/h j).toNNReal
  let gm (f : Film) := g (timeShift (-a) f)
  have mG : Measurable gm := lg.continuous.measurable.comp (timeShift_meas _)
  have tclip : (∫ f,g (physicalClamp a b ab.le f) ∂V)=∫ f,physicalTest a T T0.le g f ∂V := by
    have mA : Measurable (physicalClamp a b ab.le) := physical_clamp_meas _ _ _
    rw [←integral_map mA.aemeasurable lg.continuous.measurable.aestronglyMeasurable,
      interval_law_stationary V (ideal_native_stationary k c hc) ab.le,
      integral_map (timeShift_meas _).aemeasurable lg.continuous.measurable.aestronglyMeasurable,
      integral_map (clipRegular_measurable T _).aemeasurable mG.aestronglyMeasurable]
    rfl
  have near (j : ℕ) :
      |(∫ f,g (physicalClamp a b ab.le f) ∂μ j)-
        (∫ z,epochTest a T (h j) g z ∂V.prod (p j))|≤2*B*(2*T*h j) := by
    obtain ⟨P,prob,lp⟩ := exact_word_tape k c hc (approximation_length_pos j)
      (approximation_step_pos j) (approximation_step_le_one j)
    let _ : IsProbabilityMeasure P := prob
    let U := (idealGrid k c hc (h j)).prod (p j)
    have event : ∀ E,MeasurableSet E→|(box j).real E-(U.map (playbackLine T)).real E|≤2*T*h j :=
      fun E mE=>dyadic_clipped_event_error k c hc j P (Q j) lp (law j) T0 mE
    let _ : IsProbabilityMeasure (box j) :=
      (Measure.isProbabilityMeasure_map_iff
        (clipRegular_measurable _ _).aemeasurable).mpr inferInstance
    let _ : IsProbabilityMeasure (U.map (playbackLine T)) :=
      (Measure.isProbabilityMeasure_map_iff
        (playbackLine_measurable _).aemeasurable).mpr inferInstance
    have chk := event_tv_bounded_tests (box j) (U.map (playbackLine T)) B0 event gm mG (fun _=>bd _)
    have mStat : lineStationary (μ j) := word_obs_stationary k c hc j (Q j) (st j)
    have lhs : (∫ f,g (physicalClamp a b ab.le f) ∂μ j)=∫ f,gm f ∂box j := by
      rw [←integral_map (physical_clamp_meas _ _
        _).aemeasurable lg.continuous.measurable.aestronglyMeasurable,
        interval_law_stationary (μ j) mStat ab.le,
        integral_map (timeShift_meas _).aemeasurable lg.continuous.measurable.aestronglyMeasurable]
    have rhs : (∫ f,gm f ∂U.map (playbackLine T))=
        ∫ z,epochTest a T (h j) g z ∂V.prod (p j) := by
      have product := Measure.map_prod_map V (p j) (sample_measurable (h j)) (measurable_id
        (α:=Epochs))
      rw [Measure.map_id] at product
      change U=(V.prod (p j)).map (Prod.map (sample (h j)) id) at product
      rw [product,Measure.map_map (playbackLine_measurable _) ((sample_measurable _).prodMap
        measurable_id),
        integral_map ((playbackLine_measurable _).comp
          ((sample_measurable _).prodMap measurable_id)).aemeasurable
          mG.aestronglyMeasurable]
      rfl
    rw [lhs,←rhs]
    exact chk
  change Tendsto (fun j=>∫ f,g (physicalClamp a b ab.le f) ∂μ j) atTop (𝓝 _)
  rw [tclip]
  have pl := playback_test_limit V (ideal_native_stationary k c hc) a T0 B0 g lg bd
  have e0 : Tendsto (fun j=>2*B*(2*T*h j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.mul
      approximation_step_zero)
  refine Metric.tendsto_nhds.mpr fun ε ep=>?_
  filter_upwards [e0.eventually (Iio_mem_nhds (show 0<ε/2 by positivity)),
    (Metric.tendsto_nhds.mp pl (ε/2) (by positivity))] with j hj pj
  rw [Real.dist_eq] at pj ⊢
  have u := near j
  linarith [(abs_sub_le (∫ f,g (physicalClamp a b ab.le f) ∂μ j)
    (∫ z,epochTest a T (h j) g z ∂V.prod (p j)) (∫ f,physicalTest a T T0.le g f ∂V))]

private theorem uniform_clamp_test (μ : Measure Film) [IsProbabilityMeasure μ]
    {a b d : ℝ} (ab : a ≤ b) (d0 : 0 ≤ d)
    (tail : ∀ t ∉ Icc a b, weight t ≤ d) {B : ℝ} (g : Film → ℝ)
    {L : ℝ≥0} (lg : LipschitzWith L g) (bd : ∀ f, |g f| ≤ B) :
    |(∫ f,g f ∂μ)-(∫ f,g (physicalClamp a b ab f) ∂μ)|≤(L:ℝ)*d := by
  have mg := lg.continuous.measurable
  have p := bounded_integrable μ mg bd
  have q := bounded_integrable μ (mg.comp (physical_clamp_meas a b ab)) (fun f=>bd
    (physicalClamp a b ab f))
  have subEq : (∫ f,g f-g (physicalClamp a b ab f) ∂μ)=
    (∫ f,g f ∂μ)-(∫ f,g (physicalClamp a b ab f) ∂μ) := integral_sub p q
  rw [←subEq]
  apply abs_integral_le_integral_abs.trans
  have v (f : Film) : |g f-g (physicalClamp a b ab f)|≤(L:ℝ)*d := by
    have z := (lg.dist_le_mul f (physicalClamp a b ab f)).trans
      (mul_le_mul_of_nonneg_left (clamp_metric_bound a b d ab d0 tail f) (NNReal.coe_nonneg _))
    simpa only [Real.dist_eq] using z
  exact (integral_mono (p.sub q).abs (integrable_const _) v).trans_eq (by simp)

/-- The full sequence of the original stationary dyadic positive-word
CTMCs converges weakly to the actual ideal suspension in canonical
local J1, with no uniform hidden activity bound. -/
theorem native_dyadic_observed_weak (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    (Q : ∀ j, Measure (RegularPath (ApproxWord k c hc j))) [∀ j, IsProbabilityMeasure (Q j)]
    (law : ∀ j, hiddenLaw (rivalSkeleton (approximatingRival k c hc j)) ((Q j).map Subtype.val))
    (st : ∀ j t, (Q j).map (timeShift t) = Q j) :
    Tendsto (fun j=>dyadicVisibleProbability k c hc j (Q j)) atTop
      (𝓝 (⟨idealPath k c hc,inferInstance⟩ : ProbabilityMeasure Film)) := by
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
  obtain ⟨A,ha⟩:=eventually_atBot.mp (weight_atBot.eventually (Iio_mem_nhds δp))
  obtain ⟨B',hb⟩:=eventually_atTop.mp (weight_atTop.eventually (Iio_mem_nhds δp))
  let a := min A (-1)
  let b := max B' 1
  have ab : a<b := (min_le_right ..).trans_lt ((by norm_num : (-1:ℝ)<1).trans_le (le_max_right ..))
  have tail (t : ℝ) (ht : t∉Icc a b) : weight t≤δ := by
    rcases not_and_or.mp ht with e|e
    · exact (ha t ((le_of_not_ge e).trans (min_le_left ..))).le
    · exact (hb t ((le_max_left ..).trans (le_of_not_ge e))).le
  let μ (j : ℕ) := (dyadicVisibleProbability k c hc j (Q j):Measure Film)
  let V := idealPath k c hc
  let D := physicalClamp a b ab.le
  have lim := clipped_test_limit k c hc Q law st ab B0 g lg bd
  filter_upwards [Metric.tendsto_nhds.mp lim (ε/2) (by positivity)] with j hj
  have u := uniform_clamp_test (μ j) ab.le δp.le tail g lg bd
  have v := uniform_clamp_test V ab.le δp.le tail g lg bd
  have hδ : (L:ℝ)*δ≤ε/4 := by
    have x := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (a:=(L:ℝ)) zero_le_one) δp.le
    refine x.trans_eq ?_
    dsimp [δ]
    field_simp
  change dist (∫ f,g (D f) ∂μ j) (∫ f,g (D f) ∂V)<ε/2 at hj
  change dist (∫ f,g f ∂μ j) (∫ f,g f ∂V)<ε
  rw [Real.dist_eq] at hj ⊢
  have p := abs_sub_le (∫ f,g f ∂μ j) (∫ f,g (D f) ∂μ j) (∫ f,g f ∂V)
  have q := abs_sub_le (∫ f,g (D f) ∂μ j) (∫ f,g (D f) ∂V) (∫ f,g f ∂V)
  rw [abs_sub_comm (∫ f,g (D f) ∂V) _] at q
  exact (p.trans (add_le_add u (q.trans (add_le_add le_rfl v)))).trans_lt (by linarith)

/-- Use weak convergence for probability laws on the native Borel film space. -/
local instance : TopologicalSpace NativeBorelProbability := borelWeakTopology

/-- Existence of the literal original strictly positive dyadic
finite-state approximants, with actual stationary hidden observations
and full-sequence canonical local-J1 Borel weak convergence. -/
theorem native_dyadic_J1_example (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) :
    ∃ Q : ∀ j,Measure (RegularPath (ApproxWord k c hc j)),
    ∃ prob : ∀ j,IsProbabilityMeasure (Q j),
      (∀ j,hiddenLaw (rivalSkeleton (approximatingRival k c hc j)) ((Q j).map Subtype.val)) ∧
      (∀ j t,(Q j).map (timeShift t)=Q j) ∧
      Tendsto (fun j=>liftCanonical (@dyadicVisibleProbability k c hc j (Q j) (prob j))) atTop
        (𝓝 (liftCanonical (⟨idealPath k c hc,inferInstance⟩ : ProbabilityMeasure Film))) := by
  obtain ⟨Q,all⟩ := actual_dyadic_word_family k c hc
  let prob (j : ℕ) : IsProbabilityMeasure (Q j) := (all j).1
  let _ (j : ℕ) : IsProbabilityMeasure (Q j) := prob j
  have law (j : ℕ) := (all j).2.1
  have st (j : ℕ) := (all j).2.2
  refine ⟨Q,prob,law,st,?_⟩
  apply (liftCanonical_weak (fun j=>dyadicVisibleProbability k c hc j (Q j)) _).mpr
  exact native_dyadic_observed_weak k c hc Q law st

/-- The exact finite tiers of the original one-digit construction
have finite entropy, but their entropy tends to infinity. The actual
Borel weak convergence, not an extra approximation premise, is used. -/
theorem actual_one_digit_finite_tiers_diverge (c : ℝ) (hc : Real.log (3 / 2) ≤ c) :
    let C (j : ℕ) := U12B145.nativeRates (approximatingRival 0 c hc j)
    (∀ j,U12B145.extendedEntropy (C j)<⊤) ∧
      Tendsto (fun j=>U12B145.extendedEntropy (C j)) atTop (𝓝 ⊤) := by
  dsimp only
  obtain ⟨Q,prob,law,_,weak⟩ := native_dyadic_J1_example 0 c hc
  let _ (j : ℕ) : IsProbabilityMeasure (Q j) := prob j
  let R := approximatingRival 0 c hc
  let C (j : ℕ) := U12B145.nativeRates (R j)
  have reciprocal (j : ℕ) : U12B145.supportedReciprocal (C j) :=
    fun i z=>(R j).reciprocal i z
  have raw (j : ℕ) : U12B145.rawHiddenLaw (C j) ((Q j).map Subtype.val) := by
    intro l ordered F
    rw [U12B145.nativeRates_frames]
    exact law j l ordered F
  refine ⟨fun j=>?_,(U12B308.ideal_one_digit_raw_J1_divergence C
    (approxLabel 0 c hc) Q raw c hc weak).2⟩
  change U12B145.extendedEntropy (C j)<⊤
  rw [U12B145.extendedEntropy,ite_eq_left (reciprocal j)]
  exact ENNReal.ofReal_lt_top

end
end U12B321
