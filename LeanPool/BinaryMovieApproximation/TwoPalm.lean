/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.RawStopped

/-! Supports the binary-movie formalization, beginning with `traceAt`. -/

@[expose] public section
noncomputable section
namespace C195.TwoPalm
open Set Filter MeasureTheory
open A62U12.Path A62U12.Ideal U12B145 U12B176 U12B179 U12B184
open C195.RawDirectedCount C195.PalmAllocation C195.RawPalm C195.RawFirst
open scoped Topology ENNReal NNReal





variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (C : StationaryRates X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : rawHiddenLaw C (P.map Subtype.val))

open scoped Classical in
/-- Shift every observation time by `b` while retaining its original state constraint. -/
def traceAt (b : ℝ) (l : List ℝ) (F : ℝ → Set X) : List (Obs X) :=
  l.map (fun t=>(t+b,F t))

open scoped Classical in
omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem traceAt_match (f : RegularPath X) (b : ℝ) (l : List ℝ) (F : ℝ → Set X) :
    f.val∈traceEvent (traceAt b l F) ↔ f∈futureCoords b l F := by
  simp only [traceAt,traceEvent,futureCoords,futureMatch,mem_ofPred_eq,List.forall_mem_map]

open scoped Classical in
/-- Translate the time coordinate of an optional prior observation without changing its state. -/
def atPrior (b : ℝ) (p : Option (ℝ × X)) := p.map (fun u=>(u.1+b,u.2))

open scoped Classical in
omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem raw_step_translate (b t : ℝ) (p : Option (ℝ × X)) (j : X) :
    rawStep C (atPrior b p) (t+b) j=rawStep C p t j := by
  rcases p with _|⟨a,i⟩
  · rfl
  · simp [atPrior,rawStep]

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem traced_raw (b : ℝ) (l : List ℝ) (F : ℝ → Set X) (p : Option (ℝ × X)) :
    traceMass (rateSkeleton C) (atPrior b p) (traceAt b l F)=rawFrames C F p l := by
  induction l generalizing p with
  | nil => rfl
  | cons t l ih =>
    change (∑ j,rawStep C (atPrior b p) (t+b) j *
      (if j∈F t then traceMass (rateSkeleton C) (atPrior b (some (t,j))) (traceAt b l F) else 0))=_
    simp only [raw_step_translate,ih,rawFrames]

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem instant (t : ℝ) (x e : X) :
    (rateSkeleton C).step (some (t,x)) t e=@ite ℝ≥0∞ (x=e) (Classical.propDecidable _) 1 0 := by
  by_cases h : x=e <;> simpa [h] using raw_instant C t x e

open scoped Classical in
include law in
omit [IsProbabilityMeasure P] in
theorem actual_trace (l : List (Obs X)) (ord : weakFrames l) :
    P (Subtype.val ⁻¹' traceEvent l)=traceMass (rateSkeleton C) none l := by
  rw [←Measure.map_apply measurable_subtypeVal (traceMeas l),
    hidden_weak_rectangles _ (rateSkeleton_law C P law) (instant C) l ord]

open scoped Classical in
/-- Use the first mask at negative times and the second mask from time zero onward. -/
def mergeMasks (F G : ℝ → Set X) (t : ℝ) := if t<0 then F t else G t

open scoped Classical in
omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem merge_match (f : RegularPath X) (b : ℝ) (pre post : List ℝ) (F G : ℝ → Set X)
    (neg : ∀ u ∈ pre, u < 0) (pos : ∀ u ∈ post, 0 < u) :
    f∈futureCoords b (pre++post) (mergeMasks F
      G) ↔ f∈futureCoords b pre F ∧ f∈futureCoords b post G := by
  simp only [futureCoords,futureMatch,mem_ofPred_eq,List.forall_mem_append]
  constructor
  · intro h
    refine ⟨fun u hu=>?_,fun u hu=>?_⟩
    · simpa only [mergeMasks,ite_eq_left (neg u hu)] using h.1 u hu
    · simpa only [mergeMasks,ite_eq_right (not_lt.mpr (pos u hu).le)] using h.2 u hu
  · rintro ⟨h,k⟩
    refine ⟨fun u hu=>?_,fun u hu=>?_⟩
    · simpa only [mergeMasks,ite_eq_left (neg u hu)] using h u hu
    · simpa only [mergeMasks,ite_eq_right (not_lt.mpr (pos u hu).le)] using k u hu

open scoped Classical in
include law in
omit [IsProbabilityMeasure P] in
/-- Exact, arbitrary finite deterministic pre/post cylinder split
at the endpoints of a directed edge sample. -/
theorem deterministic_two_sided {a b : ℝ} (ab : a < b) (x e : X) (l r : List ℝ)
    (F G : ℝ → Set X) (lo : l.Pairwise (· < ·)) (ro : r.Pairwise (· < ·))
    (pre : ∀ u ∈ l, u + b < a) (post : ∀ u ∈ r, 0 < u) :
    P (pairEvent a b x e ∩ futureCoords b (l ++ r) (mergeMasks F G)) =
      P (futureCoords b l F ∩ regPin a x) *
          ENNReal.ofReal (propM (rawGenerator C) (b - a) x e) *
        rawFrames C G (some (0, e)) r := by
  have neg (u) (hu : u ∈ l) : u < 0 := by linarith [pre u hu]
  let L := traceAt b l F
  let R := traceAt b r G
  let A : Obs X := (a, { x })
  let B : Obs X := (b, { e })
  have lo' : weakFrames L := lo.map _ (fun _ _ h => by dsimp; linarith)
  have ro' : weakFrames R := ro.map _ (fun _ _ h => by dsimp; linarith)
  have low (u) (hu : u ∈ L) : u.1 ≤ a := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    exact (pre t ht).le
  have high (u) (hu : u ∈ R) : b ≤ u.1 := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    dsimp
    linarith [post t ht]
  have ordA : weakFrames (L ++ [A]) := by
    apply List.pairwise_append.mpr
    refine ⟨lo', by simp, ?_⟩
    intro u hu v hv
    have eq : v = A := List.mem_singleton.mp hv
    rw [eq]
    exact low u hu
  have ord : weakFrames (L ++ A :: B :: R) := by
    apply List.pairwise_append.mpr
    refine ⟨lo', List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨high, ro'⟩⟩, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hr
      · exact ab.le
      · exact ab.le.trans (high v hr)
    · intro u hu v hv
      rcases List.mem_cons.mp hv with rfl | h
      · exact low u hu
      · exact
          (low u hu).trans
            (by
              rcases List.mem_cons.mp h with rfl | hr
              · exact ab.le
              · exact ab.le.trans (high v hr))
  have obs :
    Subtype.val ⁻¹' traceEvent (L ++ A :: B :: R) =
      pairEvent a b x e ∩ futureCoords b (l ++ r) (mergeMasks F G) := by
    ext f
    change (∀ q ∈ L ++ A :: B :: R, f.val q.1 ∈ q.2) ↔ _
    rw [mem_inter_iff, merge_match f b l r F G neg post]
    simp only [List.forall_mem_append, List.forall_mem_cons, A, B, mem_singleton_iff,
      pairEvent, mem_ofPred_eq]
    change (f.val ∈ traceEvent L ∧ f.val a = x ∧ f.val b = e ∧ f.val ∈ traceEvent R) ↔ _
    rw [traceAt_match, traceAt_match]
    tauto
  have obsA :
    (Subtype.val ⁻¹' traceEvent (L ++ [A]) : Set (RegularPath X)) =
      futureCoords b l F ∩ regPin a x := by
    ext f
    change (∀ q ∈ L ++ [A], f.val q.1 ∈ q.2) ↔ _
    simp only [List.forall_mem_append, List.forall_mem_singleton, A, mem_singleton_iff,
      mem_inter_iff]
    change (f.val ∈ traceEvent L ∧ f.val a = x) ↔ _
    exact and_congr_left (fun _ => traceAt_match f b l F)
  rw [← obs, ← obsA, actual_trace C P law _ ord, actual_trace C P law _ ordA,
    pinned_trace (rateSkeleton C) a x none L (B :: R)]
  have tail :
    traceMass (rateSkeleton C) (some (a, x)) (B :: R) =
      ENNReal.ofReal (propM (rawGenerator C) (b - a) x e) * rawFrames C G (some (0, e)) r := by
    simp only [traceMass, rateSkeleton, rawStep, B, mem_singleton_iff, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ]
    have id : some (b, e) = atPrior b (some (0, e)) := by simp [atPrior]
    change _ * traceMass (rateSkeleton C) (some (b, e)) (traceAt b r G) = _
    rw [id, traced_raw C b r G]
  rw [tail, mul_assoc]

open scoped Classical in
include law in
theorem translate_pre_pin (a b : ℝ) (x : X) (l : List ℝ) (F : ℝ → Set X) :
    P (futureCoords b l F ∩ regPin a x)=P (futureCoords (b-a) l F ∩ regPin 0 x) := by
  have ev := raw_stationary C P law a
  have eq : timeShift a ⁻¹' (futureCoords (b-a) l F ∩ regPin 0 x) =
      futureCoords b l F ∩ regPin a x := by
    ext f
    change ((∀ t∈l,f.val (t+(b-a)+a)∈F t) ∧ f.val (0+a)=x) ↔ _
    simp [futureCoords,futureMatch,regPin,add_assoc]
  rw [←eq]
  exact ev.measure_preimage ((futureCoords_meas ..).inter (regPin_meas ..)).nullMeasurableSet

open scoped Classical in
omit [IsProbabilityMeasure P] in
omit [DecidableEq X] in
theorem pre_pin_unnormalized (x : X) (px : 0 < C.π x) (δ : ℝ) (l : List ℝ) (F : ℝ → Set X) :
    P (futureCoords δ l F ∩ regPin 0 x)=
      ENNReal.ofReal (C.π x)*rawPin C P x (futureCoords δ l F) := by
  rw [rawPin,smul_apply,smul_eq_mul,Measure.restrict_apply (futureCoords_meas ..),←mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr px).ne' ENNReal.ofReal_ne_top,one_mul]

open scoped Classical in
include law in
theorem mean_two_sided (n : ℕ) (x e : X) (px : 0 < C.π x) (ne : x ≠ e)
    (l r : List ℝ) (F G : ℝ → Set X)
    (lo : l.Pairwise (· < ·)) (ro : r.Pairwise (· < ·))
    (pre : ∀ u ∈ l, u + mesh n < 0) (post : ∀ u ∈ r, 0 < u) :
    (∫⁻ f,endpointMarkCount n x e (l++r) (mergeMasks F G) f ∂P) =
      (∫⁻ f,endCellCount n x e f ∂P) *
        rawPin C P x (futureCoords (mesh n) l F) * rawFrames C G (some (0,e)) r := by
  simp only [endpointMarkCount,ne,ite_false]
  rw [expected_end_cells C P (pairLaw_of_raw C P law) n x e ne,
    lintegral_finsetSum _ (fun i _=>measurable_const.indicator
      ((pairEvent_meas ..).inter (futureCoords_meas ..)))]
  have term (i : Fin (2^n)) :
      (∫⁻ f,(pairEvent (beginning n i.val) (ending n i.val) x e ∩
          futureCoords (ending n i.val) (l++r) (mergeMasks F G)).indicator (fun _=>1) f ∂P) =
      ENNReal.ofReal (C.π x*propM (rawGenerator C) (mesh n) x e) *
        rawPin C P x (futureCoords (mesh n) l F) * rawFrames C G (some (0,e)) r := by
    have ed : beginning n i.val<ending n i.val := by unfold ending; linarith [mesh_pos n]
    have bef (u) (hu : u∈l) : u+ending n i.val<beginning n i.val := by
      unfold ending
      linarith [pre u hu]
    rw [lintegral_indicator ((pairEvent_meas ..).inter (futureCoords_meas ..)),setLIntegral_one,
      deterministic_two_sided C P law ed x e l r F G lo ro bef post,
      translate_pre_pin C P law,show ending n i.val-beginning n i.val=mesh n by simp [ending],
      pre_pin_unnormalized C P x px,ENNReal.ofReal_mul px.le]
    ac_rfl
  simp_rw [term]
  simp [Finset.sum_const,nsmul_eq_mul,mul_assoc]

open scoped Classical in
omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem pre_event_stabilizes (f : RegularPath X) (l : List ℝ) (F : ℝ → Set X) :
    ∀ᶠ n in atTop,f∈futureCoords (mesh n) l F ↔ f∈futureCoords 0 l F := by
  choose b ub agrees using fun u : ℝ=>(f.property u).1
  have fin : ({u : ℝ | u∈l}:Set ℝ).Finite := by
    classical
    convert l.toFinset.finite_toSet using 1
    ext u
    simp
  have small : ∀ᶠ n in atTop, ∀ u∈l,mesh n<b u-u := by
    apply (eventually_all_finite fin).mpr
    intro u _
    exact mesh_lim.eventually (Iio_mem_nhds (sub_pos.mpr (ub u)))
  filter_upwards [small] with n h
  have v (u : ℝ) (hu : u∈l) : f.val (u+mesh n)=f.val u :=
    agrees u _ (by linarith [mesh_pos n]) (by linarith [h u hu])
  simp only [futureCoords,futureMatch,mem_ofPred_eq,add_zero]
  constructor <;> intro p u hu
  · simpa only [v u hu] using p u hu
  · simpa only [v u hu] using p u hu

open scoped Classical in
include law in
omit [IsProbabilityMeasure P] in
theorem pre_pin_limit (x : X) (px : 0 < C.π x) (l : List ℝ) (F : ℝ → Set X) :
    Tendsto (fun n=>rawPin C P x (futureCoords (mesh n) l F)) atTop
      (𝓝 (rawPin C P x (futureCoords 0 l F))) := by
  let μ := rawPin C P x
  let _ : IsProbabilityMeasure μ := pin_probability C P law x px
  let A (d : ℝ) := futureCoords d l F
  let I (d : ℝ) := (A d).indicator (fun _ : RegularPath X =>(1:ℝ≥0∞))
  have meas (d : ℝ) : MeasurableSet (A d) := futureCoords_meas ..
  have bound (d : ℝ) (f : RegularPath X) : I d f ≤ 1 := by
    by_cases p : f∈A d <;> simp [I,p]
  have df := tendsto_lintegral_of_dominated_convergence (μ:=μ) (f:=I 0) (fun _=>1)
    (fun n=>measurable_const.indicator (meas (mesh n)))
    (fun n=>Filter.Eventually.of_forall (bound (mesh n))) (by simp)
    (Filter.Eventually.of_forall fun f=>by
      apply tendsto_const_nhds.congr'
      filter_upwards [pre_event_stabilizes f l F] with n h
      change (A 0).indicator (fun _=>(1:ℝ≥0∞)) f=(A (mesh n)).indicator (fun _=>1) f
      by_cases b : f∈A 0
      · rw [Set.indicator_of_mem b,Set.indicator_of_mem (h.mpr b)]
      · rw [Set.indicator_of_notMem b,Set.indicator_of_notMem (mt h.mp b)])
  simpa only [I,lintegral_indicator (meas _),setLIntegral_one] using df

open scoped Classical in
include law in
/-- The exact stationary marked intensity of each literal crossing,
tested by arbitrary signed finite cylinders, with post-time ties read
at the actual right-continuous value. -/
theorem true_two_sided_cylinder (x e : X) (flux : 0 < C.π x * C.rate x e)
    (l r : List ℝ) (F G : ℝ → Set X)
    (lo : l.Pairwise (· < ·)) (ro : r.Pairwise (· < ·))
    (pre : ∀ u ∈ l, u < 0) (post : ∀ u ∈ r, 0 < u) :
    (∫⁻ f,countFuture x e (l++r) (mergeMasks F G) f ∂P) =
      ENNReal.ofReal (C.π x*C.rate x e) *
        rawPin C P x (futureCoords 0 l F) * rawFrames C G (some (0,e)) r := by
  let k := l++r
  let H := mergeMasks F G
  have px : 0<C.π x := pos_of_mul_pos_left flux (C.nonneg x e)
  have ne : x≠e := by
    intro eq
    subst e
    simp [C.diagonal] at flux
  let _ : IsProbabilityMeasure (rawPin C P x) := pin_probability C P law x px
  have pair := pairLaw_of_raw C P law
  have good := all_good_ae C P pair
  have conv := tendsto_lintegral_of_dominated_convergence (μ:=P) allCounts
    (fun n=>endpointMarkCount_meas n x e k H)
    (fun n=>good.mono (fun f h=>(endpointMarkCount_le n x e k H f).trans
      (endCellCount_le_all f h n x e)))
    (all_raw_counts_finite C P pair)
    (good.mono (fun f h=>(tendsto_const_nhds (x:=countFuture x e k H f)).congr'
      ((right_mark_eventually_exact f h x e k H).mono (fun _ q=>q.symm))))
  have lim1 := end_cells_flux_limit C P pair x e
  have lim2 := pre_pin_limit C P law x px l F
  have lim3 := ENNReal.Tendsto.mul_const (b:=rawFrames C G (some (0,e)) r)
    (ENNReal.Tendsto.mul lim1 (Or.inr (measure_ne_top _ _)) lim2 (Or.inr ENNReal.ofReal_ne_top))
    (Or.inr (frames_ne_top C G _ _))
  have eventually_pre : ∀ᶠ n in atTop,∀ u∈l,u+mesh n<0 := by
    have fin : ({u : ℝ | u∈l}:Set ℝ).Finite := by
      classical
      convert l.toFinset.finite_toSet using 1
      ext u
      simp
    apply (eventually_all_finite fin).mpr
    intro u h
    apply (mesh_lim.eventually (Iio_mem_nhds (neg_pos.mpr (pre u h)))).mono
    intro n hh
    change mesh n < -u at hh
    linarith
  apply tendsto_nhds_unique conv
  apply lim3.congr'
  filter_upwards [eventually_pre] with n h
  exact (mean_two_sided C P law n x e px ne l r F G lo ro h post).symm

open scoped Classical in
/-- State-valued ray defined strictly before the origin. -/
abbrev PastRay (X : Type*) := Iio (0:ℝ) → X
open scoped Classical in
/-- A pair of strict past and strict future rays, excluding the center time. -/
abbrev RayPair (X : Type*) := PastRay X × FutureRay X

open scoped Classical in
/-- The path strictly before `t`, re-indexed by negative offsets. -/
def pastRay (t : ℝ) (f : RegularPath X) : PastRay X := fun u=>f.val ((u:ℝ)+t)

open scoped Classical in
omit [DecidableEq X] in
omit [Fintype X] in
theorem pastRay_joint_meas [Finite X] : Measurable (fun p : ℝ×RegularPath X=>pastRay p.1 p.2) := by
  classical
  let := Fintype.ofFinite X
  exact
    ((ray_meas (S:=X) (Iio 0)).comp (observeReg_meas id)).comp shift_flow_meas

open scoped Classical in
/-- Strict past and strict future cut from the same path at time `t`. -/
def bothRay (t : ℝ) (f : RegularPath X) : RayPair X := (pastRay t f,postRay t f)

open scoped Classical in
omit [DecidableEq X] in
omit [Fintype X] in
theorem bothRay_joint_meas [Finite X] : Measurable (fun p : ℝ×RegularPath X=>bothRay p.1 p.2) := by
  classical
  let := Fintype.ofFinite X
  exact
    pastRay_joint_meas.prodMk postRay_joint_meas

open scoped Classical in
/-- Counting measure on directed jumps marked by both surrounding rays. -/
def bothPoint (x e : X) (f : RegularPath X) : Measure (RayPair X) :=
  (Measure.count.restrict (jumpSet f x e)).map (fun t=>bothRay t f)

open scoped Classical in
omit [Fintype X] in
omit [DecidableEq X] in
theorem bothPoint_apply [Finite X]
    (x e : X) (f : RegularPath X) {B : Set (RayPair X)} (mB : MeasurableSet B) :
    bothPoint x e f B=((jumpSet f x e∩{t | bothRay t f∈B}).ncard:ℝ≥0∞) := by
  classical
  let : Fintype X := Fintype.ofFinite X
  have mt : Measurable (fun t=>bothRay t f) := bothRay_joint_meas.comp (measurable_id.prodMk
    measurable_const)
  unfold bothPoint
  rw [Measure.map_apply mt mB,Measure.restrict_apply (mB.preimage mt),inter_comm,
    Measure.count_apply_finite _ ((finite_jumpSet f x e).inter_of_left _),
    Set.ncard_eq_toFinset_card _ ((finite_jumpSet f x e).inter_of_left _)]

open scoped Classical in
include law in
omit [IsProbabilityMeasure P] in
theorem bothPoint_ae (x e : X) {B : Set (RayPair X)} (mB : MeasurableSet B) :
    AEMeasurable (fun f=>bothPoint x e f B) P := by
  let D : Set (ℝ×RegularPath X) := (fun p=>bothRay p.1 p.2) ⁻¹' B
  have mD := mB.preimage (bothRay_joint_meas (X:=X))
  have h := raw_marked_edge_count_ae C P law 1 (by norm_num) x e (D:=D) mD
  apply h.congr
  exact Filter.Eventually.of_forall fun f=>(bothPoint_apply x e f mB).symm

open scoped Classical in
include law in
/-- Average the two-sided marked jump counting measure under the path law. -/
def twoIntensity (x e : X) : Measure (RayPair X) :=
  Measure.ofMeasurable (fun B _=>∫⁻ f,bothPoint x e f B ∂P) (by simp)
    (fun B mB dis=>by
      simp_rw [measure_iUnion dis mB]
      exact lintegral_tsum (fun i=>bothPoint_ae C P law x e (mB i)))

open scoped Classical in
include law in
theorem twoIntensity_apply (x e : X) {B : Set (RayPair X)} (mB : MeasurableSet B) :
    twoIntensity C P law x e B=∫⁻ f,((jumpSet f x e∩{t | bothRay t f∈B}).ncard:ℝ≥0∞) ∂P := by
  rw [twoIntensity,Measure.ofMeasurable_apply _ mB]
  simp_rw [bothPoint_apply x e _ mB]

open scoped Classical in
include law in
theorem twoIntensity_mass (x e : X) : twoIntensity C P law x e univ=ENNReal.ofReal
    (C.π x*C.rate x e) := by
  rw [twoIntensity_apply C P law x e MeasurableSet.univ]
  simpa only [mem_univ,Set.ofPred_true,inter_univ,realCount] using
    expected_directed_count_unit_of_pairs C P (pairLaw_of_raw C P law) x e

open scoped Classical in
include law in
theorem twoIntensity_zero (x e : X) (zero : C.π x * C.rate x e = 0) :
    twoIntensity C P law x e=0 := by
  apply Measure.measure_univ_eq_zero.mp
  rw [twoIntensity_mass C P law,zero,ENNReal.ofReal_zero]

open scoped Classical in
/-- Strict-past distribution under the path law pinned at `x` at time zero. -/
def beforePin (x : X) : Measure (PastRay X) := (rawPin C P x).map (pastRay 0)
open scoped Classical in
/-- Strict-future distribution under the path law pinned at `x` at time zero. -/
def afterPin (x : X) : Measure (FutureRay X) := (rawPin C P x).map (postRay 0)

open scoped Classical in
omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem sorted_atom_coordinates {D : Set ℝ} (J : Finset D) (v : J → X) :
    ∃ l : List ℝ,∃ F : ℝ→Set X,l.Pairwise (·<·) ∧ (∀ t∈l,t∈D) ∧
      ∀ f : RegularPath X,∀ t : ℝ,
        (fun u : D=>f.val ((u:ℝ)+t))∈atom J v ↔ f∈futureCoords t l F := by
  let l := (J.sort (·≤·)).map (fun t : D => (t:ℝ))
  let F (t : ℝ) : Set X :=
    if ht : t∈D then
      if hj : (⟨t,ht⟩:D)∈J then {v ⟨_,hj⟩} else univ
    else univ
  have sort_lt : (J.sort (·≤·)).Pairwise (·<·) := by
    have le := J.pairwise_sort (·≤·)
    have nd : (J.sort (·≤·)).Pairwise (·≠·) := J.sort_nodup (·≤·)
    exact (List.pairwise_and_iff.mpr ⟨le,nd⟩).imp (fun h=>lt_of_le_of_ne h.1 h.2)
  have ord : l.Pairwise (·<·) := sort_lt.map _ (fun _ _ hh=>hh)
  have inD (t : ℝ) (h : t∈l) : t∈D := by
    obtain ⟨u,_,rfl⟩:=List.mem_map.mp h
    exact u.property
  refine ⟨l,F,ord,inD,fun f t=>?_⟩
  change J.restrict (fun u : D=>f.val ((u:ℝ)+t))=v ↔ ∀ u∈l,f.val (u+t)∈F u
  constructor
  · intro h u um
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp um
    have ja := (Finset.mem_sort (·≤·)).mp ha
    have obs := congrFun h (⟨a,ja⟩ : J)
    change f.val ((a:ℝ)+t)=v ⟨a,ja⟩ at obs
    simpa only [F,dite_eq_left a.property,dite_eq_left ja,mem_singleton_iff] using obs
  · intro z
    funext a
    have ha : (a.val:ℝ) ∈ l := List.mem_map.mpr ⟨a.val,(Finset.mem_sort (·≤·)).mpr a.property,rfl⟩
    have h := z _ ha
    change f.val ((a.val:ℝ)+t)=v a
    simpa only [F,dite_eq_left a.val.property,dite_eq_left a.property,mem_singleton_iff] using h

open scoped Classical in
omit [DecidableEq X] in
omit [Fintype X] in
theorem product_atom_ext [Finite X] {I J : Type*}
    (μ ν : Measure ((I → X) × (J → X))) [IsFiniteMeasure μ]
    (h : ∀ (S : Finset I) (u : S → X) (T : Finset J) (v : T → X),
      μ (atom S u ×ˢ atom T v) = ν (atom S u ×ˢ atom T v)) :
    μ=ν := by
  classical
  let := Fintype.ofFinite X
  have section_left (B : Set (J→X)) {M : Measure ((I→X)×(J→X))} {A : Set (I→X)} (mA :
    MeasurableSet A) :
      ((M.restrict (univ ×ˢ B)).map Prod.fst) A=M (A ×ˢ B) := by
    rw [Measure.map_apply measurable_fst mA,Measure.restrict_apply (mA.preimage measurable_fst)]
    congr 1
    ext p
    simp
  have section_right (A : Set (I→X)) {M : Measure ((I→X)×(J→X))} {B : Set (J→X)} (mB :
    MeasurableSet B) :
      ((M.restrict (A ×ˢ univ)).map Prod.snd) B=M (A ×ˢ B) := by
    rw [Measure.map_apply measurable_snd mB,Measure.restrict_apply (mB.preimage measurable_snd)]
    congr 1
    ext p
    simp [and_comm]
  have extend (A : Set (I→X)) (mA : MeasurableSet A) (T : Finset J) (v : T→X) :
      μ (A ×ˢ atom T v)=ν (A ×ˢ atom T v) := by
    rw [←section_left _ mA,←section_left _ mA]
    apply congrArg (fun M : Measure (I→X)=>M A)
    apply atom_ext
    intro S u
    rw [section_left _ (atom_meas S u),section_left _ (atom_meas S u)]
    exact h S u T v
  apply Measure.ext_prod
  intro A B mA mB
  rw [←section_right _ mB,←section_right _ mB]
  apply congrArg (fun M : Measure (J→X)=>M B)
  apply atom_ext
  intro T v
  rw [section_right _ (atom_meas T v),section_right _ (atom_meas T v)]
  exact extend A mA T v

open scoped Classical in
include law in
/-- Full two-sided law at an actual raw directed crossing. Under its
positive intensity, the stationary pre-history pinned at the outgoing
state and the actual future pinned at the incoming state are independent.
This is an equality of measures, not just finite cylinders. -/
theorem actual_two_sided_palm (x e : X) (flux : 0 < C.π x * C.rate x e) :
    twoIntensity C P law x e =
      ENNReal.ofReal (C.π x * C.rate x e) • (beforePin C P x).prod (afterPin C P e) := by
  have px : 0 < C.π x := pos_of_mul_pos_left flux (C.nonneg x e)
  have pe := dest_positive C x e flux
  let _ : IsProbabilityMeasure (rawPin C P x) := pin_probability C P law x px
  let _ : IsProbabilityMeasure (rawPin C P e) := pin_probability C P law e pe
  let _ : IsProbabilityMeasure (beforePin C P x) := by unfold beforePin; infer_instance
  let _ : IsProbabilityMeasure (afterPin C P e) := by unfold afterPin; infer_instance
  let _ : IsFiniteMeasure (twoIntensity C P law x e) :=
    ⟨by rw [twoIntensity_mass C P law]; exact ENNReal.ofReal_lt_top⟩
  let _ :
    IsFiniteMeasure
      (ENNReal.ofReal (C.π x * C.rate x e) • (beforePin C P x).prod (afterPin C P e)) :=
    ⟨by rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
  apply product_atom_ext
  intro S u T v
  obtain ⟨l, F, lo, neg, fr⟩ := sorted_atom_coordinates S u
  obtain ⟨r, G, ro, pos, gr⟩ := sorted_atom_coordinates T v
  have af (f : RegularPath X) (t : ℝ) : pastRay t f ∈ atom S u ↔ f ∈ futureCoords t l F :=
    fr f t
  have ag (f : RegularPath X) (t : ℝ) : postRay t f ∈ atom T v ↔ f ∈ futureCoords t r G :=
    gr f t
  have both (f : RegularPath X) :
    {t | bothRay t f ∈ atom S u ×ˢ atom T v} = markTimes (l ++ r) (mergeMasks F G) f := by
    ext t
    change
      (pastRay t f ∈ atom S u ∧ postRay t f ∈ atom T v) ↔
        f ∈ futureCoords t (l ++ r) (mergeMasks F G)
    rw [af, ag, merge_match f t l r F G neg pos]
  have m (d : ℝ) : Measurable (pastRay d : RegularPath X → PastRay X) :=
    pastRay_joint_meas.comp (measurable_const.prodMk measurable_id)
  have n (d : ℝ) : Measurable (postRay d : RegularPath X → FutureRay X) :=
    postRay_joint_meas.comp (measurable_const.prodMk measurable_id)
  have ef : pastRay 0 ⁻¹' atom S u = futureCoords 0 l F := Set.ext (fun f => af f 0)
  have eg : postRay 0 ⁻¹' atom T v = futureCoords 0 r G := Set.ext (fun f => ag f 0)
  rw [twoIntensity_apply C P law x e ((atom_meas S u).prod (atom_meas T v)), smul_apply,
    smul_eq_mul, Measure.prod_prod, beforePin, afterPin,
    Measure.map_apply (m 0) (atom_meas S u), Measure.map_apply (n 0) (atom_meas T v), ef, eg,
    raw_pin_conditional_cylinder C P law e pe r G ro pos, ← mul_assoc]
  simp_rw [both]
  exact true_two_sided_cylinder C P law x e flux l r F G lo ro neg pos

open scoped Classical in
include law in
theorem normalized_two_palm (x e : X) (flux : 0 < C.π x * C.rate x e) :
    let k := ENNReal.ofReal (C.π x * C.rate x e)
    k⁻¹ • twoIntensity C P law x e = (beforePin C P x).prod (afterPin C P e) ∧
      IsProbabilityMeasure (k⁻¹ • twoIntensity C P law x e) := by
  intro k
  have h : k⁻¹ • twoIntensity C P law x e = (beforePin C P x).prod (afterPin C P e) := by
    rw [actual_two_sided_palm C P law x e flux, ← smul_assoc]
    change (k⁻¹ * k) • (beforePin C P x).prod (afterPin C P e) = _
    rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr flux).ne' ENNReal.ofReal_ne_top,
      one_smul]
  refine ⟨h, ?_⟩
  let _ : IsProbabilityMeasure (rawPin C P x) :=
    pin_probability C P law x (pos_of_mul_pos_left flux (C.nonneg _ _))
  let _ : IsProbabilityMeasure (rawPin C P e) :=
    pin_probability C P law e (dest_positive C x e flux)
  let _ : IsProbabilityMeasure (beforePin C P x) := by unfold beforePin; infer_instance
  let _ : IsProbabilityMeasure (afterPin C P e) := by unfold afterPin; infer_instance
  rw [h]
  infer_instance

open scoped Classical in
omit [IsProbabilityMeasure P] in
omit [DecidableEq X] in
theorem afterPin_extend (e : X) : (afterPin C P e).map (extendZero e)=postPin C P e := by
  classical
  have me : Measurable (postRay 0 : RegularPath X→FutureRay X) :=
    postRay_joint_meas.comp (measurable_const.prodMk measurable_id)
  rw [afterPin,postPin,Measure.map_map (extendZero_meas e) me]
  apply Measure.map_congr
  exact (rawPin_start C P e).mono (fun f hp=>extendZero_agrees hp)

open scoped Classical in
include law in
/-- Arbitrary measurable marks of the exact negative ray and the exact
nonnegative post-crossing movie can now be taken simultaneously. The
left boundary microstate is x, and the right-continuous value at zero
is the arrived microstate e, not a conflation of the two. -/
theorem two_sided_readouts (x e : X) (flux : 0 < C.π x * C.rate x e) {Y Z : Type*}
    [MeasurableSpace Y] [MeasurableSpace Z] (A : PastRay X → Y) (B : PositiveRay X → Z)
    (mA : Measurable A) (mB : Measurable B) :
    (twoIntensity C P law x e).map (Prod.map A (B ∘ extendZero e)) =
      ENNReal.ofReal (C.π x * C.rate x e) •
        ((beforePin C P x).map A).prod ((postPin C P e).map B) := by
  let _ : IsProbabilityMeasure (rawPin C P e) :=
    pin_probability C P law e (dest_positive C x e flux)
  let _ : IsProbabilityMeasure (afterPin C P e) := by unfold afterPin; infer_instance
  have mp : Measurable (Prod.map A (B ∘ extendZero e)) :=
    (mA.comp measurable_fst).prodMk ((mB.comp (extendZero_meas e)).comp measurable_snd)
  rw [actual_two_sided_palm C P law x e flux, Measure.map_smul _ mp.aemeasurable, ←
    Measure.map_prod_map _ _ mA (mB.comp (extendZero_meas e)), ←
    Measure.map_map mB (extendZero_meas e), afterPin_extend C P e]

open scoped Classical in
include law in
/-- Actual two-sided entrance intensity, with an arbitrary measurable
past-flank test, all finite central durations of a stopped directed
itinerary including the real terminal hold, and any actual remainder mark. -/
theorem two_sided_stopped_clocks (d : X → Bool) (a x : X) (flow : 0 < C.π a * C.rate a x)
    {A : Set (PastRay X)} (_mA : MeasurableSet A) (T : C195.RawStopped.Tape X)
    (legal : C195.RawStopped.colorPlan d x T) (mT : ∀ k ∈ T, MeasurableSet k.2)
    {B : Set (PositiveRay X)} (mB : MeasurableSet B) :
    (twoIntensity C P law a x)
        (A ×ˢ
          (extendZero x ⁻¹'
            (C195.RawStopped.tapeTest T B ∩ C195.RawStopped.colorStop d T.length))) =
      ENNReal.ofReal (C.π a * C.rate a x) *
        (beforePin C P a A *
          (C195.RawStopped.embedded C x T *
            (C195.RawStopped.clocks C x T * postPin C P (C195.RawStopped.terminal x T) B))) := by
  let _ : IsProbabilityMeasure (rawPin C P x) :=
    pin_probability C P law x (dest_positive C a x flow)
  let _ : IsProbabilityMeasure (afterPin C P x) := by unfold afterPin; infer_instance
  have mS :=
    (C195.RawStopped.tapeTest_meas T mT mB).inter (C195.RawStopped.colorStop_meas d T.length)
  rw [actual_two_sided_palm C P law a x flow, smul_apply, smul_eq_mul, Measure.prod_prod, ←
    Measure.map_apply (extendZero_meas x) mS, afterPin_extend C P x,
    C195.RawStopped.stopped_clock_cylinder C P law d x
      ⟨dest_positive C a x flow, arrival_live C a x flow⟩ T legal mT mB]

open scoped Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
omit [Fintype X] in
/-- The two signs retain the actual left and right boundary states:
the strict past has the pre-crossing left germ, while filling zero in
the nonnegative post-ray uses the actual arrived value. -/
theorem crossing_boundary_germs (f : RegularPath X) (t : ℝ) (x e : X) (h : Jump
    f x e t) [Finite X] :
    (∃ r : ℝ,0<r ∧ ∀ u : Iio (0:ℝ),-r<u.val→pastRay t f u=x) ∧
      extendZero e (postRay t f)=wholeMovie (timeShift t f) := by
  classical
  let := Fintype.ofFinite X
  refine ⟨?_,C195.RawStopped.postRay_extend_actual f t e h.2.1⟩
  obtain ⟨a,at',left⟩:=h.2.2
  refine ⟨t-a,sub_pos.mpr at',fun u up=>?_⟩
  have uneg : (u:ℝ)<0 := u.property
  exact left (u.val+t) (by linarith) (by linarith)

end C195.TwoPalm
