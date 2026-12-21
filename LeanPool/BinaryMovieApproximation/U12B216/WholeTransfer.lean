/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B216.PoissonCompletion
public import LeanPool.BinaryMovieApproximation.U12B213.FixedGridTimed
public import LeanPool.BinaryMovieApproximation.U12B209.Exhaustion

/-! The missing selected mass is bounded by the unselected completion
deficiency. Hence the finite observed-box comparisons give a whole
selected proxy expectation without any assumed raw Palm convergence. -/

@[expose] public section
namespace U12B216
open Set Filter MeasureTheory U12B206 U12B209 U12B213
open A62U12.Ideal (epochLaw)
open scoped Topology ENNReal NNReal
noncomputable section




/-- Mean count of tested physical marks in the indicated finite box. -/
def boxedMean (V : Measure Film) (l r m : ℕ) (G : Set (Fin (l + r) → ℝ)) : ℝ :=
  ∫ f,nativeMarks (boxLo m) (boxHi m) l r G f ∂V

/-- Mean of the full physical mark count over the film law. -/
def wholeMean (V : Measure Film) (l r : ℕ) (G : Set (Fin (l + r) → ℝ)) : ℝ :=
  ∫ f,fullNativeMarks l r G f ∂V

/-- Mean timed-packet count in the central unit window under the product of word and epoch laws. -/
def epochMean (P : Measure GridWord) (h : ℝ) (l r m : ℕ) (G : Set (Fin (l + r) → ℝ)) : ℝ :=
  ∫ p,fullTimed (horizon m) m ((m:ℝ)+1) l r G p ∂P.prod (epochLaw ((horizon m)/h).toNNReal)

theorem native_box_add_complement (a b : ℤ) (l r : ℕ) (G : Set (Fin (l + r) → ℝ)) (f : Film) :
    nativeMarks a b l r G f+nativeMarks a b l r Gᶜ f=nativeMarks a b l r Set.univ f := by
  unfold nativeMarks
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _=>by
    by_cases h : blockDurations (physicalBlock a b l r i f)∈G <;> simp [h])

theorem full_mark_add_complement (l r : ℕ) (G : Set (Fin (l + r) → ℝ)) (f : Film) :
    fullNativeMarks l r G f+fullNativeMarks l r Gᶜ f=fullNativeMarks l r Set.univ f := by
  have A := (physical_exhaustion l r G f).add (physical_exhaustion l r Gᶜ f)
  simp_rw [native_box_add_complement] at A
  exact tendsto_nhds_unique A (physical_exhaustion l r Set.univ f)

theorem selected_deficiency_pathwise (l r m : ℕ) (G : Set (Fin (l + r) → ℝ)) (f : Film) :
    0≤fullNativeMarks l r G f-nativeMarks (boxLo m) (boxHi m) l r G f ∧
      fullNativeMarks l r G f-nativeMarks (boxLo m) (boxHi m) l r G f≤
        trueCount f-nativeMarks (boxLo m) (boxHi m) l r Set.univ f := by
  refine ⟨sub_nonneg.mpr (box_mark_le_full l r G f m),?_⟩
  have A := native_box_add_complement (boxLo m) (boxHi m) l r G f
  have B := full_mark_add_complement l r G f
  have C := box_mark_le_full l r Gᶜ f m
  have D := (fullNativeMarks_bounds l r Set.univ f).2
  linarith

theorem whole_integrable (V : Measure Film) (finite : Integrable trueCount V)
    (l r : ℕ) {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G) :
    Integrable (fullNativeMarks l r G) V := by
  apply finite.mono' (fullNativeMarks_measurable l r mG).aestronglyMeasurable
  exact Eventually.of_forall (fun f=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (fullNativeMarks_bounds l r G f).1]
    exact (fullNativeMarks_bounds l r G f).2)

theorem boxed_integrable (V : Measure Film) (finite : Integrable trueCount V)
    (l r m : ℕ) {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G) :
    Integrable (nativeMarks (boxLo m) (boxHi m) l r G) V := by
  apply finite.mono' (nativeMarks_measurable _ _ l r mG).aestronglyMeasurable
  exact Eventually.of_forall (fun f=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (nativeMarks_bounded _ _ l r G f).1]
    exact (nativeMarks_bounded _ _ l r G f).2)

theorem measured_deficiency (V : Measure Film) (finite : Integrable trueCount V)
    (l r m : ℕ) {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G) :
    0≤wholeMean V l r G-boxedMean V l r m G ∧
      wholeMean V l r G-boxedMean V l r m G≤
        (∫ f,trueCount f ∂V)-boxedMean V l r m Set.univ := by
  unfold wholeMean boxedMean
  rw [←integral_sub (whole_integrable V finite l r mG) (boxed_integrable V finite l r m mG),
    ←integral_sub finite (boxed_integrable V finite l r m MeasurableSet.univ)]
  exact ⟨integral_nonneg (fun f=>(selected_deficiency_pathwise l r m G f).1),
    integral_mono ((whole_integrable V finite l r mG).sub (boxed_integrable V finite l r m mG))
      (finite.sub (boxed_integrable V finite l r m MeasurableSet.univ))
      (fun f=>(selected_deficiency_pathwise l r m G f).2)⟩

theorem measured_whole_bounded (V : Measure Film) (finite : Integrable trueCount V)
    (l r : ℕ) {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G) :
    0≤wholeMean V l r G ∧ wholeMean V l r G≤∫ f,trueCount f ∂V := by
  exact ⟨integral_nonneg (fun f=>(fullNativeMarks_bounds l r G f).1),
    integral_mono (whole_integrable V finite l r mG) finite
      (fun f=>(fullNativeMarks_bounds l r G f).2)⟩

theorem epochMean_fixed (Pn : ℕ → Measure GridWord) (P : Measure GridWord)
    [∀ n, IsProbabilityMeasure (Pn n)] [IsProbabilityMeasure P] (wc : WordConverges Pn P)
    {h : ℝ} (h0 : 0 < h) (l r m : ℕ) {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G) :
    Tendsto (fun n=>epochMean (Pn n) h l r m G) atTop (𝓝 (epochMean P h l r m G)) :=
  fixed_step_physical_clock_comparison Pn P wc (horizon_pos m) h0 m ((m:ℝ)+1) l r mG

theorem boxedMean_increasing (V : Measure Film) (fin : Integrable trueCount V)
    (l r : ℕ) {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G) :
    Monotone (fun m=>boxedMean V l r m G) := by
  intro m n le
  exact integral_mono (boxed_integrable V fin l r m mG) (boxed_integrable V fin l r n mG)
    (fun f=>box_native_monotone l r G f le)

/-- Exact whole fixed-h selected expectation convergence. The inputs
proxyBox and proxyMass are the individual physical identities proved
for the actual native proxy, never an assumed whole/Palm convergence.
The unnormalized result includes q=0. -/
theorem whole_proxy_fixed_step (Pn : ℕ → Measure GridWord) (P : Measure GridWord)
    [∀ n, IsProbabilityMeasure (Pn n)] [IsProbabilityMeasure P]
    (wc : WordConverges Pn P) (st : stationaryGrid P) {h : ℝ} (h0 : 0 < h)
    (V : ℕ → Measure Film) (fin : ∀ n, Integrable trueCount (V n)) (l r : ℕ)
    (proxyMass : ∀ n, (∫ f, trueCount f ∂V n) = (Pn n).real ingress / h)
    (proxyBox : ∀ n m G, MeasurableSet G → boxedMean (V n) l r m G = epochMean (Pn n) h l r m G)
    {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G) :
    Tendsto (fun n=>wholeMean (V n) l r G) atTop
      (𝓝 (⨆ m : ℕ,epochMean P h l r m G)) := by
  let B (m : ℕ) := epochMean P h l r m G
  let X (n : ℕ) := wholeMean (V n) l r G
  let q := P.real ingress/h
  have flux : Tendsto (fun n=>(∫ f,trueCount f ∂V n)) atTop (𝓝 q) := by
    simp_rw [proxyMass]
    exact (crossing_from_words Pn P wc).div_const h
  have box (m : ℕ) (G : Set (Fin (l+r)→ℝ)) (g : MeasurableSet G) :
      Tendsto (fun n=>boxedMean (V n) l r m G) atTop (𝓝 (epochMean P h l r m G)) := by
    simp_rw [fun n=>proxyBox n m G g]
    exact epochMean_fixed Pn P wc h0 l r m g
  have mono : Monotone B := by
    intro m k le
    exact le_of_tendsto_of_tendsto (box m G mG) (box k G mG)
      (Eventually.of_forall (fun n=>boxedMean_increasing (V n) (fin n) l r mG le))
  have ref (m : ℕ) : B m≤q :=
    le_of_tendsto_of_tendsto (box m G mG) flux (Eventually.of_forall fun n=>
      calc
        _≤wholeMean (V n) l r G := sub_nonneg.mp (measured_deficiency (V n) (fin n) l r m mG).1
        _≤_ := (measured_whole_bounded (V n) (fin n) l r mG).2)
  let β := ⨆ m : ℕ,B m
  have BL : Tendsto B atTop (𝓝 β) :=
    tendsto_atTop_ciSup mono ⟨q,by rintro _ ⟨m,rfl⟩;exact ref m⟩
  have complete := whole_unselected_completion P st h0 l r
  rw [Metric.tendsto_nhds]
  intro ε ep
  obtain ⟨m,err,c⟩:=((BL.eventually (Ioo_mem_nhds
    (show β-ε/4<β by linarith) (show β<β+ε/4 by linarith))).and
    (complete.eventually (Ioi_mem_nhds (show q-ε/4<q by linarith)))).exists
  change q-ε/4<epochMean P h l r m Set.univ at c
  have lower := (box m G mG).eventually (Ioo_mem_nhds
    (show B m-ε/4<B m by linarith) (show B m<B m+ε/4 by linarith))
  have rest := ((flux.sub (box m Set.univ MeasurableSet.univ))).eventually
    (Iio_mem_nhds (show q-epochMean P h l r m Set.univ<ε/4 by linarith))
  filter_upwards [lower,rest] with n bs defl
  have d := measured_deficiency (V n) (fin n) l r m mG
  change (∫ f,trueCount f ∂V n)-boxedMean (V n) l r m Set.univ<ε/4 at defl
  dsimp only [X,B] at *
  change dist (wholeMean (V n) l r G) β<ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [err.1,err.2,bs.1,bs.2,d.1,d.2,defl]

/-- The same true-count deficiency controls the completed stationary
target at fixed mesh after the competitor limit, uniformly in gate. -/
theorem fixed_limit_deficiency (Pn : ℕ → Measure GridWord) (P : Measure GridWord)
    [∀ n, IsProbabilityMeasure (Pn n)] [IsProbabilityMeasure P]
    (wc : WordConverges Pn P) (st : stationaryGrid P) {h : ℝ} (h0 : 0 < h)
    (V : ℕ → Measure Film) (fin : ∀ n, Integrable trueCount (V n)) (l r m : ℕ)
    (proxyMass : ∀ n, (∫ f, trueCount f ∂V n) = (Pn n).real ingress / h)
    (proxyBox : ∀ n m G, MeasurableSet G → boxedMean (V n) l r m G = epochMean (Pn n) h l r m G)
    {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G) :
    0≤(⨆ m : ℕ,epochMean P h l r m G)-epochMean P h l r m G ∧
      (⨆ m : ℕ,epochMean P h l r m G)-epochMean P h l r m G≤
        P.real ingress/h-epochMean P h l r m Set.univ := by
  have w := whole_proxy_fixed_step Pn P wc st h0 V fin l r proxyMass proxyBox mG
  have box (D : Set (Fin (l+r)→ℝ)) (mD : MeasurableSet D) :
      Tendsto (fun n=>boxedMean (V n) l r m D) atTop (𝓝 (epochMean P h l r m D)) := by
    simp_rw [fun n=>proxyBox n m D mD]
    exact epochMean_fixed Pn P wc h0 l r m mD
  have flux : Tendsto (fun n=>∫ f,trueCount f ∂V n) atTop (𝓝 (P.real ingress/h)) := by
    simp_rw [proxyMass]
    exact (crossing_from_words Pn P wc).div_const h
  have k := w.sub (box G mG)
  exact ⟨le_of_tendsto_of_tendsto (tendsto_const_nhds
    (x:=(0:ℝ))) k (Eventually.of_forall fun n=>(measured_deficiency (V n) (fin n) l r m mG).1),
    le_of_tendsto_of_tendsto k (flux.sub (box Set.univ MeasurableSet.univ))
      (Eventually.of_forall fun n=>(measured_deficiency (V n) (fin n) l r m mG).2)⟩

/-- For positive observed ingress, the same whole convergence has
the true count-Palm normalization. At zero rate the unnormalized
measured conclusions remain valid without a fabricated Palm law. -/
theorem whole_proxy_palm_fixed_step (Pn : ℕ → Measure GridWord) (P : Measure GridWord)
    [∀ n, IsProbabilityMeasure (Pn n)] [IsProbabilityMeasure P]
    (wc : WordConverges Pn P) (st : stationaryGrid P) {h : ℝ} (h0 : 0 < h)
    (V : ℕ → Measure Film) (fin : ∀ n, Integrable trueCount (V n)) (l r : ℕ)
    (proxyMass : ∀ n, (∫ f, trueCount f ∂V n) = (Pn n).real ingress / h)
    (proxyBox : ∀ n m G, MeasurableSet G → boxedMean (V n) l r m G = epochMean (Pn n) h l r m G)
    (pos : 0 < P.real ingress) {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G) :
    Tendsto (fun n=>wholeMean (V n) l r G/((Pn n).real ingress/h)) atTop
      (𝓝 ((⨆ m : ℕ,epochMean P h l r m G)/(P.real ingress/h))) := by
  exact (whole_proxy_fixed_step Pn P wc st h0 V fin l r proxyMass proxyBox mG).div
    ((crossing_from_words Pn P wc).div_const h) (div_pos pos h0).ne'

/-- When the target has no oriented ingress, all its proxy bounded
and whole unnormalized selected means are literally zero. -/
theorem zero_grid_entrance_marks (P : Measure GridWord) [IsProbabilityMeasure P]
    (st : stationaryGrid P) {h : ℝ} (h0 : 0 < h)
    (zero : P.real ingress = 0) (l r m : ℕ) {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G) :
    epochMean P h l r m G=0 := by
  have up := (completed_expectation_sandwich P st (horizon_pos m) h0 m ((m:ℝ)+1) 0 l r).2 G mG
  rw [zero,zero_mul] at up
  exact le_antisymm up (integral_nonneg (fun _=>Nat.cast_nonneg _))

end
end U12B216
