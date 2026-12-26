/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.PalmAllocation
public import LeanPool.BinaryMovieApproximation.U12B184.PrefixLaw
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Exact future cylinders at genuine directed raw CTMC crossings.
Right endpoints are only a proof approximation, never observed events. -/

@[expose] public section

noncomputable section
namespace C195.RawPalm
open A62U12.Path A62U12.Ideal A62U12.Flow U12B145 U12B176
open C195.RawDirectedCount C195.PalmAllocation
open Filter MeasureTheory Set
open scoped ENNReal Topology



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- All listed future offsets from `t` satisfy their assigned state constraints. -/
def futureMatch (f : RegularPath X) (t : ℝ) (l : List ℝ) (F : ℝ → Set X) : Prop :=
  ∀ u∈l, f.val (u+t) ∈ F u

/-- Paths satisfying the indicated finite set of future observation constraints. -/
def futureCoords (t : ℝ) (l : List ℝ) (F : ℝ → Set X) : Set (RegularPath X) :=
  {f | futureMatch f t l F}

omit [DecidableEq X] in
omit [Fintype X] in
theorem futureCoords_meas [Finite X] (t : ℝ) (l : List ℝ) (F : ℝ → Set X) :
    MeasurableSet (futureCoords t l F) := by
  classical
  let := Fintype.ofFinite X
  have eq : futureCoords t l F =
      Subtype.val ⁻¹' coordEvent (fun u => F (u-t)) (l.map (·+t)) := by
    ext f
    simp [futureCoords,futureMatch,coordEvent]
  rw [eq]
  exact (coordEvent_meas _ _).preimage measurable_subtypeVal

/-- Exact cylinder mass at the right endpoint of an earlier deterministic
edge sample. Future test times are nonzero, strictly ordered and measured
relative to the end of that sample. -/
theorem pair_future_cylinder (C : StationaryRates X) (P : Measure (RegularPath X))
    (law : rawHiddenLaw C (P.map Subtype.val)) {a b : ℝ} (ab : a < b) (x e : X)
    (l : List ℝ) (F : ℝ → Set X) (ord : l.Pairwise (· < ·)) (pos : ∀ t ∈ l, 0 < t) :
    P (pairEvent a b x e ∩ futureCoords b l F) =
      ENNReal.ofReal (C.π x*propM (rawGenerator C) (b-a) x e) *
        rawFrames C F (some (0,e)) l := by
  classical
  let G (s : ℝ) : Set X := if s=a then {x} else if s=b then {e} else F (s-b)
  have ha (t : ℝ) (h : t ∈ l.map (·+b)) : b<t := by
    obtain ⟨s,sl,rfl⟩:=List.mem_map.mp h
    linarith [pos s sl]
  have hmap : (l.map (·+b)).Pairwise (·<·) := ord.map _ (fun _ _ h=>by linarith)
  have hs : (a::b::l.map (·+b)).Pairwise (·<·) := by
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨ha,hmap⟩⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ab
    · exact ab.trans (ha t ht)
  have h := law (a::b::l.map (·+b)) hs G
  rw [Measure.map_apply measurable_subtypeVal (coordEvent_meas _ _)] at h
  have dx (s : ℝ) (h : s∈l) :
      G (s+b) = F s := by
    have q := pos s h
    simp [G,show s+b≠a by linarith,show s+b≠b by linarith]
  have eq : Subtype.val ⁻¹' coordEvent G (a::b::l.map (·+b)) =
      pairEvent a b x e ∩ futureCoords b l F := by
    ext f
    simp only [mem_preimage,coordEvent,List.mem_cons,List.mem_map,mem_ofPred_eq,
      forall_eq_or_imp,mem_inter_iff,pairEvent,futureCoords,futureMatch]
    simp only [G,ite_true,Set.mem_singleton_iff,ab.ne',ite_false]
    constructor
    · rintro ⟨fa,fb,h⟩
      refine ⟨⟨fa,fb⟩,?_⟩
      intro t ht
      have v := h (t+b) ⟨t,ht,rfl⟩
      change f.val (t+b) ∈ G (t+b) at v
      rwa [dx t ht] at v
    · rintro ⟨⟨fa,fb⟩,hb⟩
      refine ⟨fa,fb,?_⟩
      rintro _ ⟨t,ht,rfl⟩
      change f.val (t+b) ∈ G (t+b)
      rw [dx t ht]
      exact hb t ht
  have tail (l' : List ℝ) (h' : ∀ t∈l', G t=F (t-b)) (p : Option (ℝ×X)) :
      rawFrames C G p l' = rawFrames C (fun t=>F (t-b)) p l' := by
    induction l' generalizing p with
    | nil => rfl
    | cons tm rest ih =>
      simp only [rawFrames,h' tm List.mem_cons_self]
      exact Finset.sum_congr rfl (fun j _=>by
        rw [ih (fun t ht=>h' t (List.mem_cons_of_mem _ ht)) (some (tm,j))])
  have gtail (t : ℝ) (ht : t ∈ l.map (·+b)) : G t=F (t-b) := by
    obtain ⟨s,sl,rfl⟩:=List.mem_map.mp ht
    simpa only [add_sub_cancel_right] using dx s sl
  rw [←eq,h]
  simp only [rawFrames,rawStep,G,ite_true,Set.mem_singleton_iff,ab.ne',ite_false,
    mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ]
  rw [tail _ gtail,show some (b,e)=translatePrior b (some (0,e)) by simp [translatePrior],
    raw_shift_frames C b _ F l, ENNReal.ofReal_mul (C.weight_nonneg x),mul_assoc]

/-- Origins on a path at which the prescribed future tests all hold. -/
def markTimes (l : List ℝ) (F : ℝ → Set X) (f : RegularPath X) : Set ℝ :=
  {t | futureMatch f t l F}

/-- Number of jumps on this edge whose future passes the given finite observation tests. -/
def countFuture (x e : X) (l : List ℝ) (F : ℝ → Set X) (f : RegularPath X) : ℝ≥0∞ :=
  ((jumpSet f x e ∩ markTimes l F f).ncard : ℝ≥0∞)

/-- Dyadic endpoint approximation to the number of jumps with a qualifying future. -/
def endpointMarkCount (n : ℕ) (x e : X) (l : List ℝ) (F : ℝ → Set X) (f : RegularPath X) : ℝ≥0∞ :=
  if x=e then 0 else ∑ i : Fin (2^n),
    (pairEvent (beginning n i.val) (ending n i.val) x e ∩
      futureCoords (ending n i.val) l F).indicator (fun _=>1) f

omit [Fintype X] in
theorem endpointMarkCount_meas [Finite X] (n : ℕ) (x e : X) (l : List ℝ) (F : ℝ → Set X) :
    Measurable (endpointMarkCount n x e l F) := by
  classical
  let := Fintype.ofFinite X
  unfold endpointMarkCount
  split
  · exact measurable_const
  · exact Finset.measurable_sum _ (fun i _ => measurable_const.indicator
      ((pairEvent_meas ..).inter (futureCoords_meas _ _ _)))

omit [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem endpointMarkCount_le (n : ℕ) (x e : X) (l : List ℝ) (F : ℝ → Set X) (f : RegularPath X) :
    endpointMarkCount n x e l F f ≤ endCellCount n x e f := by
  unfold endpointMarkCount endCellCount
  split
  · exact le_rfl
  · apply Finset.sum_le_sum
    intro i _
    exact Set.indicator_le_indicator_of_subset inter_subset_left (fun _ => bot_le) _

theorem mean_right_mark (C : StationaryRates X) (P : Measure (RegularPath X))
    (law : rawHiddenLaw C (P.map Subtype.val)) (n : ℕ) (x e : X)
    (l : List ℝ) (F : ℝ → Set X) (ord : l.Pairwise (· < ·)) (pos : ∀ t ∈ l, 0 < t) :
    (∫⁻ f,endpointMarkCount n x e l F f ∂P) =
      (∫⁻ f,endCellCount n x e f ∂P)*rawFrames C F (some (0,e)) l := by
  by_cases hx : x=e
  · simp [hx,endCellCount,endpointMarkCount]
  simp only [endpointMarkCount,hx,ite_false]
  rw [expected_end_cells C P (pairLaw_of_raw C P law) n x e hx]
  rw [lintegral_finsetSum _ (fun i _=>measurable_const.indicator
    ((pairEvent_meas ..).inter (futureCoords_meas ..)))]
  have edge (i : Fin (2^n)) : beginning n i.val < ending n i.val := by
    unfold ending
    linarith [mesh_pos n]
  simp_rw [lintegral_indicator ((pairEvent_meas ..).inter (futureCoords_meas ..)),setLIntegral_one,
    pair_future_cylinder C P law (edge _) x e l F ord pos]
  simp [ending,Finset.sum_const,nsmul_eq_mul,mul_assoc]


omit [DecidableEq X] [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- Every finitely many future coordinate of the physical marked path
stabilizes under right-side anchoring at a genuine jump. -/
theorem eventually_same_future (f : RegularPath X) (x e : X) (l : List ℝ)
    (F : ℝ → Set X) :
    ∀ᶠ n : ℕ in atTop, ∀ (i : Fin (2^n)) t,
      First f (beginning n i.val) (ending n i.val) x e t →
      (futureMatch f t l F ↔ futureMatch f (ending n i.val) l F) := by
  classical
  choose r up stable using fun t u : ℝ => (f.property (u+t)).1
  have fin : ({u : ℝ | u∈l} : Set ℝ).Finite := by
    classical
    convert l.toFinset.finite_toSet using 1
    ext u
    simp
  have small : ∀ᶠ n in atTop, ∀ t∈jumpSet f x e, ∀ u∈l, mesh n<r t u-(u+t) := by
    apply (eventually_all_finite (finite_jumpSet f x e)).2
    intro t _
    apply (eventually_all_finite fin).2
    intro u _
    exact mesh_lim.eventually (Iio_mem_nhds (sub_pos.mpr (up t u)))
  filter_upwards [small] with n mp
  intro i t ft
  have j : t∈jumpSet f x e :=
    ⟨⟨(cell_start_nonneg n i.val).trans_lt ft.1.1,
         ft.1.2.trans_le (cell_end_le_one n i)⟩,first_is_jump ft⟩
  have eq (u : ℝ) (hu : u∈l) : f.val (u+ending n i.val)=f.val (u+t) := by
    apply stable t u _ (by linarith [ft.1.2])
    have b := mp t j u hu
    unfold ending
    linarith [ft.1.1]
  unfold futureMatch
  constructor
  · intro h u hu
    rw [eq u hu]
    exact h u hu
  · intro h u hu
    rw [←eq u hu]
    exact h u hu

omit [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem right_mark_eventually_exact [Finite X] (f : RegularPath X) (good : ∀ i j, Good f i j)
    (x e : X) (l : List ℝ) (F : ℝ → Set X) :
    ∀ᶠ n in atTop, endpointMarkCount n x e l F f = countFuture x e l F f := by
  classical
  let := Fintype.ofFinite X
  filter_upwards [eventually_same_future f x e l F, eventually_first_ends f,
    all_jumps_eventually (good x e)] with n fut ends all
  have goal :
      endpointMarkCount n x e l F f = observedMarked n x e (markTimes l F f) f := by
    classical
    by_cases ne : x=e
    · subst e
      have bad (i : Fin (2^n)) : f ∉ markedCell n i.val x x (markTimes l F f) := by
        intro h
        obtain ⟨t,_,ft⟩ := (marked_cell_literal _ _ _ _ _ _).mp h
        exact ft.2.2.1 rfl
      simp [endpointMarkCount,observedMarked,Set.indicator_of_notMem,bad]
    simp only [endpointMarkCount,ne,ite_false,observedMarked]
    apply Finset.sum_congr rfl
    intro i _
    have link : f ∈ (pairEvent (beginning n i.val) (ending n i.val) x e ∩ futureCoords
      (ending n i.val) l F)
      ↔ f∈markedCell n i.val x e (markTimes l F f) := by
      rw [marked_cell_literal]
      constructor
      · rintro ⟨⟨hx,he⟩,hm⟩
        obtain ⟨t,j,ft⟩ := end_difference_gives_first f good n i x hx (he ▸ Ne.symm ne)
        have eq : j=e := (ends i x j t ft).symm.trans he
        have hit : First f (beginning n i.val) (ending n i.val) x e t := eq ▸ ft
        exact ⟨t,(fut i t hit).mpr hm,hit⟩
      · rintro ⟨t,mt,ft⟩
        exact ⟨⟨ft.2.1,ends i x e t ft⟩,(fut i t ft).mp mt⟩
    by_cases v : f∈markedCell n i.val x e (markTimes l F f)
    · simp [Set.indicator_of_mem v,Set.indicator_of_mem (link.mpr v)]
    · simp [Set.indicator_of_notMem v,Set.indicator_of_notMem (fun h=>v (link.mp h))]
  rw [goal,marked_count_card,all]
  rfl

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem frames_ne_top (C : StationaryRates X) (F : ℝ → Set X)
    (p : Option (ℝ × X)) (l : List ℝ) :
    rawFrames C F p l ≠ ⊤ := by
  induction l generalizing p with
  | nil => simp [rawFrames]
  | cons t l ih =>
    unfold rawFrames
    apply ENNReal.sum_ne_top.mpr
    intro x _
    apply ENNReal.mul_ne_top
    · cases p <;> simp [rawStep]
    · split
      · exact ih _
      · exact ENNReal.zero_ne_top

theorem all_raw_counts_finite (C : StationaryRates X) (P : Measure (RegularPath X))
    (pair : PairLaw C P) : (∫⁻ f,allCounts f ∂P) ≠ ⊤ := by
  have meas (x e : X) : AEMeasurable (fun f => realCount f x e) P := by
    refine (Measurable.iSup (fun n => observedCount_meas n x e)).aemeasurable.congr ?_
    exact (all_good_ae C P pair).mono (fun _ good => count_sup_exact (good x e))
  unfold allCounts
  rw [lintegral_finsetSum' Finset.univ (f:=fun x f => ∑ e, realCount f x e)
    (fun x _ => Finset.aemeasurable_fun_sum _ (fun e _ => meas x e))]
  have inner (x : X) : (∫⁻ f,∑ e,realCount f x e ∂P) =
        ∑ e,∫⁻ f,realCount f x e ∂P :=
    lintegral_finsetSum' Finset.univ (f:=fun e f => realCount f x e) (fun e _ => meas x e)
  simp_rw [inner,expected_directed_count_unit_of_pairs C P pair]
  exact ENNReal.sum_ne_top.mpr fun x _ => ENNReal.sum_ne_top.mpr fun e _ =>
    ENNReal.ofReal_ne_top

/-- The actual marked stationary count at every real directed crossing
has the exact finite future-cylinder law started in the physical
successor. The endpoint-grid variables are confined to the proof. -/
theorem true_future_count_cylinder (C : StationaryRates X) (P : Measure (RegularPath X))
    (law : rawHiddenLaw C (P.map Subtype.val)) (x e : X)
    (l : List ℝ) (F : ℝ → Set X) (ord : l.Pairwise (· < ·)) (pos : ∀ t ∈ l, 0 < t) :
    (∫⁻ f,countFuture x e l F f ∂P) =
      ENNReal.ofReal (C.π x*C.rate x e)*rawFrames C F (some (0,e)) l := by
  have pair := pairLaw_of_raw C P law
  have g := all_good_ae C P pair
  have h := tendsto_lintegral_of_dominated_convergence (μ:=P) allCounts
    (fun n => endpointMarkCount_meas n x e l F)
    (fun n => g.mono (fun f hf => (endpointMarkCount_le n x e l F f).trans
      (endCellCount_le_all f hf n x e)))
    (all_raw_counts_finite C P pair)
    (g.mono (fun f hf =>
      (tendsto_const_nhds (x:=countFuture x e l F f)).congr'
        ((right_mark_eventually_exact f hf x e l F).mono (fun _ v=>v.symm))))
  have h' := ENNReal.Tendsto.mul_const (b:=rawFrames C F (some (0,e)) l)
    (end_cells_flux_limit C P pair x e) (Or.inr (frames_ne_top C F _ _))
  apply tendsto_nhds_unique h
  exact h'.congr (fun n => (mean_right_mark C P law n x e l F ord pos).symm)

theorem true_future_count_zero (C : StationaryRates X) (P : Measure (RegularPath X))
    (law : rawHiddenLaw C (P.map Subtype.val)) (x e : X)
    (zero : C.π x * C.rate x e = 0) (l : List ℝ) (F : ℝ → Set X) :
    (∫⁻ f,countFuture x e l F f ∂P) = 0 := by
  apply le_antisymm _ bot_le
  have ge : countFuture x e l F ≤ fun f => realCount f x e := by
    intro f
    change ((jumpSet f x e ∩ markTimes l F f).ncard:ℝ≥0∞) ≤ ((jumpSet f x e).ncard:ℝ≥0∞)
    exact_mod_cast ncard_le_ncard (inter_subset_left (t:=markTimes l F f)) (finite_jumpSet f x e)
  apply (lintegral_mono ge).trans
  rw [expected_directed_count_unit_of_pairs C P (pairLaw_of_raw C P law),zero,ENNReal.ofReal_zero]
  exact le_rfl

theorem true_countPalm_future_cylinder (C : StationaryRates X) (P : Measure (RegularPath X))
    (law : rawHiddenLaw C (P.map Subtype.val)) (x e : X)
    (flux : 0 < C.π x * C.rate x e)
    (l : List ℝ) (F : ℝ → Set X) (ord : l.Pairwise (· < ·)) (pos : ∀ t ∈ l, 0 < t) :
    (∫⁻ f,countFuture x e l F f ∂P) / (∫⁻ f,realCount f x e ∂P) =
      rawFrames C F (some (0,e)) l := by
  rw [true_future_count_cylinder C P law x e l F ord pos,
    expected_directed_count_unit_of_pairs C P (pairLaw_of_raw C P law) x e]
  rw [mul_comm,ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr flux).ne' ENNReal.ofReal_ne_top]


/-- State-valued path indexed by strictly positive times, excluding the origin. -/
abbrev FutureRay (X : Type*) := Ioi (0:ℝ) → X

/-- The path strictly after `t`, re-indexed by positive offsets. -/
def postRay (t : ℝ) (f : RegularPath X) : FutureRay X :=
  fun u => f.val ((u:ℝ)+t)

omit [DecidableEq X] in
omit [Fintype X] in
theorem postRay_joint_meas [Finite X] : Measurable (fun p : ℝ×RegularPath X =>
    postRay p.1 p.2) := by
  classical
  let := Fintype.ofFinite X
  exact
    ((ray_meas (S:=X) (Ioi 0)).comp (observeReg_meas id)).comp shift_flow_meas

/-- Counting measure on directed jump times pushed forward to their post-jump rays. -/
def pointMeasure (x e : X) (f : RegularPath X) : Measure (FutureRay X) :=
  (Measure.count.restrict (jumpSet f x e)).map (fun t => postRay t f)

omit [Fintype X] in
omit [DecidableEq X] in
theorem pointMeasure_apply [Finite X] (x e : X) (f : RegularPath X) {B : Set (FutureRay X)} (mB :
    MeasurableSet B) :
    pointMeasure x e f B = ((jumpSet f x e ∩ {t | postRay t f∈B}).ncard:ℝ≥0∞) := by
  classical
  let : Fintype X := Fintype.ofFinite X
  have mt : Measurable (fun t => postRay t f) :=
    postRay_joint_meas.comp (measurable_id.prodMk measurable_const)
  unfold pointMeasure
  rw [Measure.map_apply mt mB,Measure.restrict_apply (mB.preimage mt),inter_comm,
    Measure.count_apply_finite _ ((finite_jumpSet f x e).inter_of_left _),
      Set.ncard_eq_toFinset_card _ ((finite_jumpSet f x e).inter_of_left _)]

theorem pointMeasure_ae (C : StationaryRates X) (P : Measure (RegularPath X))
    (law : rawHiddenLaw C (P.map Subtype.val)) (x e : X) {B : Set (FutureRay X)}
    (mB : MeasurableSet B) : AEMeasurable (fun f => pointMeasure x e f B) P := by
  let A : Set (ℝ×RegularPath X) := (fun p => postRay p.1 p.2) ⁻¹' B
  have ma := mB.preimage (postRay_joint_meas (X:=X))
  have h := C195.PalmAllocation.raw_marked_edge_count_ae C P law 1 (by norm_num) x e (D:=A) ma
  apply h.congr
  exact Filter.Eventually.of_forall fun f => (pointMeasure_apply x e f mB).symm

/-- The actual finite directed-crossing counting measure pushed onto
the genuine strictly positive postcrossing ray, before normalization. -/
def rayIntensity (C : StationaryRates X) (P : Measure (RegularPath X))
    (law : rawHiddenLaw C (P.map Subtype.val)) (x e : X) : Measure (FutureRay X) :=
  Measure.ofMeasurable (fun B _ => ∫⁻ f,pointMeasure x e f B ∂P) (by simp)
    (fun B mB dis => by
      simp_rw [measure_iUnion dis mB]
      exact lintegral_tsum (fun i => pointMeasure_ae C P law x e (mB i)))

theorem intensity_apply (C : StationaryRates X) (P : Measure (RegularPath X))
    (law : rawHiddenLaw C (P.map Subtype.val)) (x e : X) {B : Set (FutureRay X)}
    (mB : MeasurableSet B) :
    rayIntensity C P law x e B=∫⁻ f,((jumpSet f x e∩{t | postRay t f∈B}).ncard:ℝ≥0∞) ∂P := by
  rw [rayIntensity,Measure.ofMeasurable_apply _ mB]
  simp_rw [pointMeasure_apply x e _ mB]

theorem intensity_mass (C : StationaryRates X) (P : Measure (RegularPath X))
    (law : rawHiddenLaw C (P.map Subtype.val)) (x e : X) :
    rayIntensity C P law x e univ = ENNReal.ofReal (C.π x*C.rate x e) := by
  rw [intensity_apply C P law x e MeasurableSet.univ]
  simpa only [mem_univ,Set.ofPred_true,inter_univ,realCount] using
    expected_directed_count_unit_of_pairs C P (pairLaw_of_raw C P law) x e

theorem intensity_zero (C : StationaryRates X) (P : Measure (RegularPath X))
    (law : rawHiddenLaw C (P.map Subtype.val)) (x e : X) (zero : C.π x * C.rate x e = 0) :
    rayIntensity C P law x e = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  rw [intensity_mass C P law,zero,ENNReal.ofReal_zero]

/-- Normalize the stationary path law restricted to state `e` at time zero. -/
def rawPin (C : StationaryRates X) (P : Measure (RegularPath X)) (e : X) :=
  (ENNReal.ofReal (C.π e))⁻¹ • P.restrict (regPin 0 e)

theorem raw_pin_future_mass (C : StationaryRates X) (P : Measure (RegularPath X))
    (law : rawHiddenLaw C (P.map Subtype.val)) (e : X) (l : List ℝ) (F : ℝ → Set X)
    (ord : l.Pairwise (· < ·)) (pos : ∀ t ∈ l, 0 < t) :
    P (futureCoords 0 l F ∩ regPin 0 e) =
      ENNReal.ofReal (C.π e) * rawFrames C F (some (0, e)) l := by
  classical
  let G (t : ℝ) := if t = 0 then ({ e } : Set X) else F t
  have h := law (0 :: l) (List.pairwise_cons.mpr ⟨pos, ord⟩) G
  rw [Measure.map_apply measurable_subtypeVal (coordEvent_meas _ _)] at h
  have eq : Subtype.val ⁻¹' coordEvent G (0 :: l) = futureCoords 0 l F ∩ regPin 0 e := by
    ext f
    simp only [mem_preimage, coordEvent, mem_ofPred_eq, List.mem_cons, forall_eq_or_imp,
      futureCoords, futureMatch, mem_inter_iff, regPin, add_zero, G, ite_true,
      mem_singleton_iff]
    constructor
    · rintro ⟨pin, rest⟩
      exact ⟨fun t ht => by simpa [(pos t ht).ne'] using rest t ht, pin⟩
    · rintro ⟨rest, pin⟩
      exact ⟨pin, fun t ht => by simpa [(pos t ht).ne'] using rest t ht⟩
  have tail (ls : List ℝ) (positive : ∀ r ∈ ls, 0 < r) (p : Option (ℝ × X)) :
    rawFrames C G p ls = rawFrames C F p ls := by
    induction ls generalizing p with
    | nil => rfl
    | cons r ls ih =>
      rw [rawFrames, rawFrames]
      apply Finset.sum_congr rfl
      intro i _
      simp only [G, (positive r List.mem_cons_self).ne', ite_false]
      rw [ih (fun t ht => positive t (List.mem_cons_of_mem _ ht))]
  rw [← eq, h, rawFrames]
  simp only [rawStep, G, ite_true, mem_singleton_iff, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ]
  rw [tail l pos]

theorem raw_pin_conditional_cylinder (C : StationaryRates X) (P : Measure (RegularPath X))
    (law : rawHiddenLaw C (P.map Subtype.val)) (e : X) (pe : 0 < C.π e)
    (l : List ℝ) (F : ℝ → Set X) (ord : l.Pairwise (· < ·)) (pos : ∀ t ∈ l, 0 < t) :
    rawPin C P e (futureCoords 0 l F) = rawFrames C F (some (0,e)) l := by
  rw [rawPin,smul_apply,smul_eq_mul,Measure.restrict_apply (futureCoords_meas ..),
    raw_pin_future_mass C P law e l F ord pos,←mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr pe).ne' ENNReal.ofReal_ne_top,one_mul]

theorem pin_probability (C : StationaryRates X) (P : Measure (RegularPath X))
    (law : rawHiddenLaw C (P.map Subtype.val)) (e : X) (pe : 0 < C.π e) :
    IsProbabilityMeasure (rawPin C P e) := by
  have h := raw_pin_conditional_cylinder C P law e pe [] (fun _=>univ) (by simp) (by simp)
  exact ⟨by simpa [futureCoords,futureMatch,rawFrames] using h⟩

omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem dest_positive (C : StationaryRates X) (x e : X)
    (flux : 0 < C.π x * C.rate x e) : 0<C.π e := by
  by_contra h
  have p := pos_of_mul_pos_left flux (C.nonneg x e)
  rw [rate_closed C ⟨x,p⟩ h,mul_zero] at flux
  exact lt_irrefl _ flux

/-- No normalization is made at zero flux. At nonzero flux the entire
future ray measure, including every measurable future stopped readout,
is the actual deterministic pin at the post-crossing state. -/
theorem raw_future_intensity_eq_pin (C : StationaryRates X) (P : Measure (RegularPath X))
    (law : rawHiddenLaw C (P.map Subtype.val)) (x e : X)
    (flux : 0 < C.π x * C.rate x e) :
    rayIntensity C P law x e =
      ENNReal.ofReal (C.π x*C.rate x e) • (rawPin C P e).map (postRay 0) := by
  have fe := dest_positive C x e flux
  let _ : IsFiniteMeasure (rayIntensity C P law x e) :=
    ⟨by rw [intensity_mass C P law]; exact ENNReal.ofReal_lt_top⟩
  apply atom_ext
  intro J v
  let l := (J.sort (·≤·)).map (fun t : Ioi (0:ℝ) => (t:ℝ))
  let F (t : ℝ) : Set X :=
    if ht : t ∈ Ioi (0:ℝ) then
      if hj : (⟨t,ht⟩ : Ioi (0:ℝ))∈J then {v ⟨_,hj⟩} else univ
    else univ
  have sort_lt : (J.sort (·≤·)).Pairwise (·<·) := by
    have le := J.pairwise_sort (·≤·)
    have nd : (J.sort (·≤·)).Pairwise (·≠·) := J.sort_nodup (·≤·)
    exact (List.pairwise_and_iff.mpr ⟨le,nd⟩).imp (fun h=>lt_of_le_of_ne h.1 h.2)
  have ord : l.Pairwise (·<·) := sort_lt.map _ (fun _ _ hh=>hh)
  have pos (t : ℝ) (h : t∈l) : 0<t := by
    obtain ⟨u,_,rfl⟩:=List.mem_map.mp h
    exact u.property
  have read (p : RegularPath X) (t : ℝ) : postRay t p∈atom J v ↔ futureMatch p t l F := by
    change J.restrict (postRay t p)=v ↔ ∀ u∈l,p.val (u+t)∈F u
    constructor
    · intro h u um
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp um
      have ja := (Finset.mem_sort (·≤·)).mp ha
      have obs := congrFun h (⟨a,ja⟩ : J)
      change p.val ((a:ℝ)+t)=v ⟨a,ja⟩ at obs
      simpa only [F,dite_eq_left a.property,dite_eq_left ja,mem_singleton_iff] using obs
    · intro z
      funext a
      have ha : (a.val:ℝ) ∈ l := List.mem_map.mpr ⟨a.val,(Finset.mem_sort (·≤·)).mpr a.property,rfl⟩
      have h := z _ ha
      change p.val ((a.val:ℝ)+t)=v a
      simpa only [F,dite_eq_left a.val.property,dite_eq_left a.property,mem_singleton_iff] using h
  have dim : Measurable (postRay 0 : RegularPath X→FutureRay X) :=
    postRay_joint_meas.comp (measurable_const.prodMk measurable_id)
  rw [intensity_apply C P law x e (atom_meas J v),smul_apply,smul_eq_mul,
    Measure.map_apply dim (atom_meas J v)]
  have eq (f : RegularPath X) : {t | postRay t f∈atom J v} = markTimes l F f :=
    Set.ext (fun t=>read f t)
  simp_rw [eq]
  have pre : postRay 0 ⁻¹' atom J v = futureCoords 0 l F := Set.ext (fun t => read t 0)
  rw [pre,raw_pin_conditional_cylinder C P law e fe l F ord pos]
  exact true_future_count_cylinder C P law x e l F ord pos

theorem normalized_actual_Palm_ray (C : StationaryRates X) (P : Measure (RegularPath X))
    (law : rawHiddenLaw C (P.map Subtype.val)) (x e : X) (flux : 0 < C.π x * C.rate x e) :
    let f := ENNReal.ofReal (C.π x * C.rate x e)
    f⁻¹ • rayIntensity C P law x e = (rawPin C P e).map (postRay 0) ∧
      IsProbabilityMeasure (f⁻¹ • rayIntensity C P law x e) := by
  intro f
  have eq : f⁻¹ • rayIntensity C P law x e = (rawPin C P e).map (postRay 0) := by
    rw [raw_future_intensity_eq_pin C P law x e flux, ← smul_assoc]
    change (f⁻¹ * f) • (rawPin C P e).map (postRay 0) = _
    rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr flux).ne' ENNReal.ofReal_ne_top,
      one_smul]
  refine ⟨eq, ?_⟩
  let _ : IsProbabilityMeasure (rawPin C P e) :=
    pin_probability C P law e (dest_positive C x e flux)
  rw [eq]
  infer_instance


/-- Adjoin an initial state to a ray previously defined only at positive times. -/
def extendZero (x : X) (r : FutureRay X) : U12B179.PositiveRay X :=
  fun t => if ht : (0:ℝ)<t.val then r ⟨t.val,ht⟩ else x

omit [Fintype X] [DecidableEq X] [MeasurableSingletonClass X] in
theorem extendZero_meas (x : X) : Measurable (extendZero x) := by
  apply Measurable.of_eval
  intro t
  unfold extendZero
  split
  · exact measurable_pi_apply _
  · exact measurable_const

omit [DecidableEq X] in
theorem rawPin_start (C : StationaryRates X) (P : Measure (RegularPath X)) (e : X) :
    ∀ᵐ f ∂rawPin C P e,f.val 0=e := by
  unfold rawPin
  exact Measure.ae_smul_measure (ae_restrict_mem (regPin_meas 0 e)) _

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem extendZero_agrees {f : RegularPath X} {e : X} (pin : f.val 0 = e) :
    extendZero e (postRay 0 f) = U12B179.wholeMovie f := by
  funext t
  change (if ht' : 0<t.val then f.val (t.val+0) else e) = f.val t.val
  by_cases ht : 0<t.val
  · rw [dite_eq_left ht,add_zero]
  · have t0 : t.val=0 := le_antisymm (not_lt.mp ht) t.property
    rw [dite_eq_right ht,t0,pin]

/-- Any genuine measurable future stopping readout, including retained
CP44–50's literal chronological prefixes and stopped probes, is sampled
by the same actual pinned competitor law at positive directed flux.
This identifies the law; it does not yet give its product clock density. -/
theorem genuine_stopped_readout (C : StationaryRates X) (P : Measure (RegularPath X))
    (law : rawHiddenLaw C (P.map Subtype.val)) (x e : X)
    {Y : Type*} [MeasurableSpace Y] (R : U12B179.PositiveRay X → Y) (mR : Measurable R)
    (flux : 0 < C.π x * C.rate x e) :
    (rayIntensity C P law x e).map (R ∘ extendZero e) =
      ENNReal.ofReal (C.π x*C.rate x e) • (rawPin C P e).map (R ∘ U12B179.wholeMovie) := by
  have dim : Measurable (postRay 0 : RegularPath X→FutureRay X) :=
    postRay_joint_meas.comp (measurable_const.prodMk measurable_id)
  rw [raw_future_intensity_eq_pin C P law x e flux,Measure.map_smul _ (mR.comp
    (extendZero_meas e)).aemeasurable,
    Measure.map_map (mR.comp (extendZero_meas e)) dim]
  congr 1
  apply Measure.map_congr
  exact (rawPin_start C P e).mono (fun _ h=>congrArg R (extendZero_agrees h))

theorem genuine_prefix_readout (C : StationaryRates X) (P : Measure (RegularPath X))
    (law : rawHiddenLaw C (P.map Subtype.val)) (x e : X) (n : ℕ)
    (flux : 0 < C.π x * C.rate x e) :
    (rayIntensity C P law x e).map (U12B184.readPrefix n ∘ extendZero e) =
      ENNReal.ofReal (C.π x*C.rate x e) • (rawPin C P e).map (U12B184.readPrefix n ∘
        U12B179.wholeMovie) :=
  genuine_stopped_readout C P law x e (U12B184.readPrefix n) (U12B184.prefix_meas n) flux

theorem zero_flux_stopped_readout (C : StationaryRates X) (P : Measure (RegularPath X))
    (law : rawHiddenLaw C (P.map Subtype.val)) (x e : X)
    {Y : Type*} [MeasurableSpace Y] (R : U12B179.PositiveRay X → Y)
    (flux : C.π x * C.rate x e = 0) :
    (rayIntensity C P law x e).map (R ∘ extendZero e) = 0 := by
  rw [intensity_zero C P law x e flux,Measure.map_zero]


section OneHold

open scoped Matrix.Norms.Operator

/-- List of `n` equally spaced probes starting one increment after the origin `a`. -/
def holdGrid (d : ℝ) (n : ℕ) (a : ℝ) : List ℝ :=
  List.ofFn (fun i : Fin n => a+((i.val:ℝ)+1)*d)

theorem holdGrid_cons (d : ℝ) (n : ℕ) (a : ℝ) :
    holdGrid d (n+1) a = (a+d)::holdGrid d n (a+d) := by
  unfold holdGrid
  rw [List.ofFn_succ]
  congr 1
  · simp
  · congr 1
    funext i
    simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one]
    ring

theorem holdGrid_ord {d : ℝ} (d0 : 0 < d) (n : ℕ) (a : ℝ) :
    (holdGrid d n a).Pairwise (·<·) := by
  rw [holdGrid,List.pairwise_ofFn]
  intro i j h
  have ij : (i.val:ℝ)<j.val := by exact_mod_cast h
  linarith [mul_lt_mul_of_pos_right ij d0]

theorem holdGrid_pos {d : ℝ} (d0 : 0 < d) (n : ℕ) :
    ∀ t∈holdGrid d n 0,0<t := by
  intro t ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
  positivity

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem ownState_grid_mass (C : StationaryRates X) (x : X) (d : ℝ) (n : ℕ) (a : ℝ) :
    rawFrames C (fun _=>{x}) (some (a,x)) (holdGrid d n a) =
      (ENNReal.ofReal (propM (rawGenerator C) d x x))^n := by
  induction n generalizing a with
  | zero => simp [holdGrid,rawFrames]
  | succ n ih =>
    rw [holdGrid_cons,rawFrames]
    simp only [mem_singleton_iff,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ]
    simp only [rawStep,add_sub_cancel_left,ih,pow_succ']
    congr 1

/-- Paths remaining in state `x` at every time in `(0,T]`. -/
def holdThrough (T : ℝ) (x : X) : Set (RegularPath X) :=
  {f | ∀ t∈Ioc 0 T, f.val t=x}

/-- Length of each of `n+1` equal time increments spanning the horizon. -/
def smallHold (T : ℝ) (n : ℕ) := T/((n:ℝ)+1)

theorem smallHold_lim (T : ℝ) : Tendsto (smallHold T) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul T
  change Tendsto (fun n : ℕ => T/((n:ℝ)+1)) atTop (𝓝 0)
  simpa only [div_eq_mul_inv,one_mul,mul_zero] using h

theorem smallHold_pos {T : ℝ} (h : 0 < T) (n : ℕ) : 0<smallHold T n := by
  unfold smallHold
  positivity

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem smallHold_test_tendsto (f : RegularPath X) (x : X) {T : ℝ} (T0 : 0 < T) :
    ∀ᶠ n : ℕ in atTop,
      f∈futureCoords 0 (holdGrid (smallHold T n) (n+1) 0) (fun _=>{x}) ↔
      f∈holdThrough T x := by
  by_cases h : f∈holdThrough T x
  · exact Filter.Eventually.of_forall (fun n=>iff_of_true (by
      intro t ht
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      change f.val ((0+((i.val:ℝ)+1)*smallHold T n)+0)=x
      simp only [zero_add,add_zero]
      apply h
      refine ⟨by positivity [smallHold_pos T0 n],?_⟩
      have le0 : (i.val:ℝ)≤n := by exact_mod_cast (Nat.lt_succ_iff.mp i.isLt)
      have le : (i.val:ℝ)+1≤(n:ℝ)+1 := by linarith
      calc
        _ ≤ ((n:ℝ)+1)*smallHold T n := mul_le_mul_of_nonneg_right le (smallHold_pos T0 n).le
        _ = T := by unfold smallHold; field_simp) h)
  change ¬∀ t∈Ioc (0:ℝ) T,f.val t=x at h
  push Not at h
  obtain ⟨t,ht,htx⟩ := h
  have notHold : f∉holdThrough T x := fun h => htx (h t ht)
  by_cases htT : t=T
  · subst t
    exact Filter.Eventually.of_forall fun n => iff_of_false (fun h => htx (by
      have mt : T∈holdGrid (smallHold T n) (n+1) 0 := by
        apply List.mem_ofFn.mpr
        refine ⟨Fin.last n,?_⟩
        simp only [Fin.val_last,zero_add,smallHold]
        field_simp
      simpa [mem_singleton_iff] using h T mt)) notHold
  obtain ⟨v,tv,stay⟩ := (f.property t).1
  filter_upwards [(smallHold_lim T).eventually (Iio_mem_nhds
      (lt_min (sub_pos.mpr (lt_of_le_of_ne ht.2 htT)) (sub_pos.mpr tv)))] with n bn
  apply iff_of_false _ notHold
  intro h
  let d := smallHold T n
  have d0 : 0<d := smallHold_pos T0 n
  let j := ⌊t/d⌋₊
  have z : 0≤t/d := (div_pos ht.1 d0).le
  have lo : ((j:ℝ)+1)*d>t := (div_lt_iff₀ d0).mp (Nat.lt_floor_add_one _)
  have hi : ((j:ℝ)+1)*d≤t+d := by nlinarith [(le_div_iff₀ d0).mp (Nat.floor_le z)]
  have upper : ((j:ℝ)+1)*d < T := by linarith [(lt_min_iff.mp bn).1]
  have up' : (j:ℝ)+1<(n:ℝ)+1 := by
    apply lt_of_mul_lt_mul_right _ d0.le
    have e : ((n:ℝ)+1)*d=T := by dsimp [d,smallHold]; field_simp
    rwa [e]
  have jb : j<n+1 := by exact_mod_cast (show (j:ℝ)<(n:ℝ)+1 from by linarith)
  have mem : ((j:ℝ)+1)*d ∈ holdGrid d (n+1) 0 := by
    apply List.mem_ofFn.mpr
    exact ⟨⟨j,jb⟩,zero_add _⟩
  have ok := h _ mem
  change f.val (((j:ℝ)+1)*d+0)=x at ok
  rw [add_zero,stay _ lo.le (by linarith [(lt_min_iff.mp bn).2])] at ok
  exact htx ok

omit [Fintype X] in
omit [DecidableEq X] in
theorem holdThrough_meas [Finite X]
    {T : ℝ} (T0 : 0 < T) (x : X) : MeasurableSet (holdThrough T x) := by
  let : Fintype X := Fintype.ofFinite X
  have eq : holdThrough T x =
      ⋃ k : ℕ, ⋂ n : ℕ, futureCoords 0 (holdGrid (smallHold T (k+n)) (k+n+1) 0) (fun _=>{x}) := by
    ext f
    constructor
    · intro h
      obtain ⟨N,hN⟩ := eventually_atTop.mp ((smallHold_test_tendsto f x T0).mono fun _ hh=>hh.mpr h)
      exact mem_iUnion.mpr ⟨N,mem_iInter.mpr (fun n=>hN _ (by omega))⟩
    · intro h
      obtain ⟨N,hn⟩:=mem_iUnion.mp h
      obtain ⟨K,hK⟩:=eventually_atTop.mp (smallHold_test_tendsto f x T0)
      exact (hK (N+K) (by omega)).mp (mem_iInter.mp hn K)
  rw [eq]
  exact MeasurableSet.iUnion (fun k=>MeasurableSet.iInter (fun n=>futureCoords_meas ..))

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem stayGrid_probability_limit (C : StationaryRates X) (x : X) {T : ℝ} (T0 : 0 < T) :
    Tendsto
      (fun n : ℕ => (ENNReal.ofReal (propM (rawGenerator C) (smallHold T n) x x)) ^ (n + 1))
      atTop (𝓝 (ENNReal.ofReal (Real.exp (-(∑ j, C.rate x j) * T)))) := by
  let p (t : ℝ) := propM (rawGenerator C) t x x
  have p0 : p 0 = 1 := by simp [p, propM]
  have d : HasDerivAt p (-(∑ j, C.rate x j)) 0 := by
    have h := hasDerivAt_exp_smul_const' (rawGenerator C) (0 : ℝ)
    have c := hasDerivAt_pi.mp (hasDerivAt_pi.mp h x) x
    change HasDerivAt p _ 0 at c
    convert c using 1;
    first
    | simp [rawGenerator, C.diagonal]
  have dl : HasDerivAt (fun t => Real.log (p t)) (-(∑ j, C.rate x j)) 0 := by
    have h := (Real.hasDerivAt_log (show p 0 ≠ 0 by simp [p0])).comp 0 d
    change HasDerivAt (Real.log ∘ p) (-(∑ j, C.rate x j)) 0
    simpa only [p0, inv_one, one_mul] using h
  have s :
    Tendsto (fun t => Real.log (p t) / t) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (-(∑ j, C.rate x j))) := by
    simpa [slope_def_field, p0, div_eq_mul_inv, mul_comm] using dl.tendsto_slope_zero_right
  have step : Tendsto (smallHold T) atTop (𝓝[Ioi (0 : ℝ)] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨smallHold_lim T, Filter.Eventually.of_forall (smallHold_pos T0)⟩
  have ex := ((s.comp step).mul_const T)
  have last :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp ex)
  have pos : ∀ᶠ n in atTop, 0 < p (smallHold T n) :=
    ((d.continuousAt.tendsto.comp (smallHold_lim T)).eventually
      (Ioi_mem_nhds (show 0 < p 0 by simp [p0])))
  apply last.congr'
  filter_upwards [pos] with n hp
  change
    ENNReal.ofReal (Real.exp (Real.log (p (smallHold T n)) / smallHold T n * T)) =
      (ENNReal.ofReal (p (smallHold T n))) ^ (n + 1)
  have h :
    Real.log (p (smallHold T n)) / smallHold T n * T =
      ((n : ℝ) + 1) * Real.log (p (smallHold T n)) :=
    by unfold smallHold; field_simp
  rw [h, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, Real.exp_natCast_mul, Real.exp_log hp,
    ENNReal.ofReal_pow hp.le]

/-- A complete continuous, not sampled, initial-hold survival test on the
actual deterministically pinned future. Waiting rate is the true exit
rate, including the zero-exit case. -/
theorem actual_initial_hold_survival (C : StationaryRates X) (P : Measure (RegularPath X))
    (law : rawHiddenLaw C (P.map Subtype.val)) (x : X) (px : 0 < C.π x) {T : ℝ} (T0 : 0 < T) :
    rawPin C P x (holdThrough T x) = ENNReal.ofReal (Real.exp (-(∑ j,C.rate x j)*T)) := by
  let ν := rawPin C P x
  let _ : IsProbabilityMeasure ν := pin_probability C P law x px
  let G (n : ℕ) := futureCoords 0 (holdGrid (smallHold T n) (n+1) 0) (fun _=>{x})
  let I (n : ℕ) := (G n).indicator (fun _ : RegularPath X=>(1:ℝ≥0∞))
  have mG (n : ℕ) := futureCoords_meas (X:=X) 0 (holdGrid (smallHold T n) (n+1) 0) (fun _=>{x})
  have lim := tendsto_lintegral_of_dominated_convergence (μ:=ν) (f:=(holdThrough T x).indicator
    (fun _=>1))
    (fun _ => 1) (fun n=>measurable_const.indicator (mG n))
    (fun n=>Filter.Eventually.of_forall (fun f=>by
      change I n f≤1
      by_cases hf : f∈G n <;> simp [I,hf]))
    (by simp) (Filter.Eventually.of_forall (fun f=>by
      apply tendsto_const_nhds.congr'
      filter_upwards [smallHold_test_tendsto f x T0] with n hn
      by_cases h : f∈holdThrough T x
      · rw [Set.indicator_of_mem h,Set.indicator_of_mem (hn.mpr h)]
      · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt hn.mp h)]))
  simp only [lintegral_indicator (holdThrough_meas T0 x),setLIntegral_one,lintegral_indicator
    (mG _)] at lim
  have right : Tendsto (fun n=>ν (G n)) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-(∑ j,C.rate x j)*T)))) :=
    (stayGrid_probability_limit C x T0).congr (fun n => by
      change (ENNReal.ofReal (propM (rawGenerator C) (smallHold T n) x x))^(n+1) =
        rawPin C P x (futureCoords 0 (holdGrid (smallHold T n) (n+1) 0) (fun _=>{x}))
      rw [raw_pin_conditional_cylinder C P law x px _ _
        (holdGrid_ord (smallHold_pos T0 n) _ _) (holdGrid_pos (smallHold_pos T0 n) _),
        ownState_grid_mass])
  exact tendsto_nhds_unique lim right

end OneHold

end C195.RawPalm
