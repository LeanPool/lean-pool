/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.TwoPalm
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzzhStencilWords

/-! Supports the binary-movie formalization, beginning with `blockClock`. -/

@[expose] public section
noncomputable section
namespace C195.ActualFlank
open Set Filter MeasureTheory
open A62U12.Path A62U12.Ideal U12B145 U12B176 U12B179 U12B184
open C195.RawDirectedCount C195.PalmAllocation C195.RawPalm C195.RawFirst C195.RawStopped
open C195.TwoPalm
open scoped Topology ENNReal NNReal





variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Exact sum of the first n microscopic holds, paired with the genuine
remaining future ray, without reading any extra tick at the boundary. -/
def blockClock : ℕ → PositiveRay X → ℝ × PositiveRay X
  | 0,z => (0,z)
  | n+1,z => ((step z).1+(blockClock n (step z).2.2).1,(blockClock n (step z).2.2).2)

theorem blockClock_meas (n : ℕ) : Measurable (blockClock (X:=X) n) := by
  induction n with
  | zero => exact measurable_const.prodMk measurable_id
  | succ n ih =>
    exact (step_meas.fst.add (ih.comp step_meas.snd.snd).fst).prodMk
      (ih.comp step_meas.snd.snd).snd

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem blockClock_holds (n : ℕ) (z : PositiveRay X) :
    (blockClock n z).1=∑ i : Fin n,((readPrefix n z).1 i).2 := by
  induction n generalizing z with
  | zero => simp [blockClock]
  | succ n ih =>
    rw [blockClock,Fin.sum_univ_succ,readPrefix]
    simp only [Fin.cons_zero,Fin.cons_succ]
    exact congrArg _ (ih (step z).2.2)

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- This is the observed complete visit, not a microstate hold.
Proof pins the remainder at the true right-continuous exiting state. -/
theorem literal_blockClock (n : ℕ) (d : X → Bool) (f : RegularPath X)
    (h : wholeMovie f ∈ colorStop d n) :
    let s := (blockClock n (wholeMovie f)).1
    0≤s ∧ (0<s ↔ 0<n) ∧ d (f.val s)=false ∧
      (∀ t ∈ Ico 0 s,d (f.val t)=true) ∧
      (blockClock n (wholeMovie f)).2=wholeMovie (timeShift s f) := by
  induction n generalizing f with
  | zero =>
    simp only [blockClock,le_refl,lt_self_iff_false,iff_self,true_and]
    exact ⟨h,fun _ ht=>(lt_irrefl _ (ht.1.trans_lt ht.2)).elim,
      congrArg wholeMovie (U12B182.timeShift_zero f).symm⟩
  | succ n ih =>
    change d (f.val 0)=true ∧ 0<(step (wholeMovie f)).1 ∧
      (step (wholeMovie f)).2.2∈colorStop d n at h
    obtain ⟨t,j,first,read⟩:=step_native_of_pos f h.2.1
    have hs := h.2.2
    rw [read] at hs
    obtain ⟨s0,_,sc,pre,tail⟩:=ih (timeShift t f) hs
    let s := (blockClock n (wholeMovie (timeShift t f))).1
    change 0≤s at s0
    change d (f.val (s+t))=false at sc
    have ts : 0<t+s := add_pos_of_pos_of_nonneg first.1.1 s0
    simp only [blockClock,read,wholeAfter]
    refine ⟨ts.le,iff_of_true ts (Nat.succ_pos _),by simpa [add_comm] using sc,?_,?_⟩
    · intro u hu
      by_cases early : u<t
      · rcases hu.1.eq_or_lt with q|q
        · simpa [←q] using h.1
        · rw [first.2.2.2.2 u q early]
          exact h.1
      · have z:=pre (u-t) ⟨sub_nonneg.mpr (le_of_not_gt early),by
          have uu : u<t+s := hu.2
          linarith⟩
        change d (f.val (u-t+t))=true at z
        simpa using z
    · rw [tail,U12B182.timeShift_add]

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem anchored_blockClock (n : ℕ) (d : X → Bool) (f : RegularPath X) (a : ℝ) (x e : X)
    (entrance : Jump f x e a) (h : extendZero e (postRay a f) ∈ colorStop d n) :
    let z := extendZero e (postRay a f)
    let s := (blockClock n z).1
    0≤s ∧ (0<s ↔ 0<n) ∧ d (f.val (a+s))=false ∧
      (∀ u∈Ico a (a+s),d (f.val u)=true) ∧
      (blockClock n z).2=wholeMovie (timeShift (a+s) f) := by
  rw [C195.RawStopped.postRay_extend_actual f a e entrance.2.1] at h ⊢
  obtain ⟨p,q,endc,pre,tail⟩:=literal_blockClock n d (timeShift a f) h
  dsimp only
  change 0≤(blockClock n (wholeMovie (timeShift a f))).1 at p
  let s := (blockClock n (wholeMovie (timeShift a f))).1
  change d (f.val (s+a))=false at endc
  exact ⟨p,q,by rw [add_comm a s];exact endc,
    fun u hu=>by
      have hh := pre (u-a) ⟨sub_nonneg.mpr hu.1,by have uu : u<a+s := hu.2;linarith⟩
      change d (f.val (u-a+a))=true at hh
      simpa using hh,
    by rw [tail,U12B182.timeShift_add]⟩

/-- Pull back both exterior tests to the exact signed Palm coordinates.
A source-state value is not substituted for the arrived state at zero. -/
def outwardPast (d : X → Bool) (r : PastRay X) : Film :=
  fun u => if h : 0<u then d (r ⟨-u,neg_neg_of_pos h⟩) else false

/-- Extend the observed labels of a future ray to all real times by assigning false before zero. -/
def outwardFuture (d : X → Bool) (r : PositiveRay X) : Film :=
  fun u => if h : 0≤u then d (r ⟨u,h⟩) else false

omit [DecidableEq X] in
omit [Fintype X] in
theorem outwardPast_meas [Finite X] (d : X → Bool) : Measurable (outwardPast d) := by
  classical
  let := Fintype.ofFinite X
  apply Measurable.of_eval
  intro q
  unfold outwardPast
  split
  · exact (measurable_of_countable d).comp (measurable_pi_apply _)
  · exact measurable_const

omit [DecidableEq X] in
omit [Fintype X] in
theorem outwardFuture_meas [Finite X] (d : X → Bool) : Measurable (outwardFuture d) := by
  classical
  let := Fintype.ofFinite X
  apply Measurable.of_eval
  intro q
  unfold outwardFuture
  split
  · exact (measurable_of_countable d).comp (measurable_pi_apply _)
  · exact measurable_const

/-- m=k+1 A holds, with k intervening B holds.
Allow the upper edges to be closed (native decoder) or open (printed text). -/
def exteriorWord (u v z : ℝ) (closed : Bool) : ℕ → List Band
  | 0 => [(v,if closed then Ioc u v else Ioo u v)]
  | k+1 => (v,if closed then Ioc u v else Ioo u v)::
      (z,if closed then Ioc 0 z else Ioo 0 z)::exteriorWord u v z closed k

theorem exteriorWord_valid (u : ℝ) {v z : ℝ} (hv : 0 ≤ v) (hz : 0 ≤ z) (closed : Bool) (k : ℕ) :
    validWord (exteriorWord u v z closed k) := by
  induction k with
  | zero =>
    intro q h
    have qeq := List.mem_singleton.mp h
    rw [qeq]
    exact ⟨hv,by split <;> first | exact measurableSet_Ioc | exact measurableSet_Ioo⟩
  | succ k ih =>
    intro q h
    simp only [exteriorWord,List.mem_cons] at h
    rcases h with rfl|rfl|h
    · exact ⟨hv,by split <;> first | exact measurableSet_Ioc | exact measurableSet_Ioo⟩
    · exact ⟨hz,by split <;> first | exact measurableSet_Ioc | exact measurableSet_Ioo⟩
    · exact ih q h

/-- Past rays whose outward-facing movie realizes the specified exterior word. -/
def leftFlank (d : X → Bool) (k : ℕ) (u v z T : ℝ) (closed : Bool) : Set (PastRay X) :=
  {r | hits T (outwardPast d r) 0 false (exteriorWord u v z closed k)}

/-- Future rays whose outward-facing movie realizes the specified exterior word. -/
def rightFlank (d : X → Bool) (k : ℕ) (u v z T : ℝ) (closed : Bool) : Set (PositiveRay X) :=
  {r | hits T (outwardFuture d r) 0 false (exteriorWord u v z closed k)}

omit [DecidableEq X] in
omit [Fintype X] in
theorem leftFlank_meas [Finite X] (d : X → Bool) (k : ℕ) (u v z T : ℝ) (closed : Bool)
    (hv : 0 ≤ v) (hz : 0 ≤ z) : MeasurableSet (leftFlank d k u v z T closed) := by
  classical
  let := Fintype.ofFinite X
  exact
    hits_meas (outwardPast_meas d) measurable_const _ _ _ (exteriorWord_valid u hv hz closed k)

omit [DecidableEq X] in
omit [Fintype X] in
theorem rightFlank_meas [Finite X] (d : X → Bool) (k : ℕ) (u v z T : ℝ) (closed : Bool)
    (hv : 0 ≤ v) (hz : 0 ≤ z) : MeasurableSet (rightFlank d k u v z T closed) := by
  classical
  let := Fintype.ofFinite X
  exact
    hits_meas (outwardFuture_meas d) measurable_const _ _ _ (exteriorWord_valid u hv hz closed k)

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem leftFlank_literal (d : X → Bool) (k : ℕ) (u v z T : ℝ) (closed : Bool)
    (hT : 0 ≤ T) (f : RegularPath X) (a : ℝ) :
    pastRay a f∈leftFlank d k u v z T closed ↔
      hits T (fun t=>d (f.val (a-t))) 0 false (exteriorWord u v z closed k) := by
  apply hits_local _ _ hT
  intro t t0 ht
  simp [outwardPast,t0,pastRay,sub_eq_add_neg,add_comm]

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem rightFlank_literal (d : X → Bool) (k : ℕ) (u v z T : ℝ) (closed : Bool)
    (hT : 0 ≤ T) (f : RegularPath X) (a : ℝ) :
    wholeMovie (timeShift a f)∈rightFlank d k u v z T closed ↔
      hits T (fun t=>d (f.val (a+t))) 0 false (exteriorWord u v z closed k) := by
  apply hits_local _ _ hT
  intro t t0 ht
  unfold outwardFuture
  rw [dite_eq_left t0.le]
  change d (f.val (t+a))=d (f.val (a+t))
  rw [add_comm]

omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem right_obs (d : X → Bool) (f : RegularPath X) (t : ℝ) :
    ∃ r>t,∀ s,t≤s→s<r→d (f.val s)=d (f.val t) := by
  obtain ⟨r,tr,h⟩:=(f.property t).1
  exact ⟨r,tr,fun s hs hsr=>congrArg d (h s hs hsr)⟩

omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem clipped_color_exit [Finite X] (d : X → Bool) (f : RegularPath X) {T s : ℝ}
    (hT : 0 ≤ T) (s0 : 0 < s) (exit : d (f.val s) = false)
    (before : ∀ t ∈ Ico 0 s, d (f.val t) = true) :
    seek T 0 (observeReg d f) false=min T s := by
  let : Fintype X := Fintype.ofFinite X
  obtain ⟨r,sr,after⟩:=right_obs d f s
  have h := seek_step (m:=observeReg d f) (b:=false) hT (show (0:ℝ)≤0 from le_rfl) s0 sr
    (fun t t0 ts=>by change d (f.val t) ≠ false; rw [before t ⟨t0.le,ts⟩]; decide)
    (fun t st tr=>by change d (f.val t)=false; exact (after t st.le tr).trans exit)
  rwa [min_eq_right hT] at h

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem cap_default (d : X → Bool) (f : RegularPath X) (T : ℝ)
    (stay : ∀ t ≥ 0, d (f.val t) = true) :
    seek T 0 (observeReg d f) false=T := by
  have equal (q : ℚ) : probe T 0 (observeReg d f) false q=T := by
    unfold probe
    split
    · rename_i h
      have dz := stay (q:ℝ) h.1
      exact False.elim (Bool.noConfusion (dz.symm.trans h.2.2.2))
    · rfl
  simp only [seek,equal,ciInf_const]

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- Exact physical central-bin test from the *Boolean* ray, equals
the union of microscopic stopped-clock strata with the same duration.
A center with only a clipped or absent exit cannot pass the test. -/
theorem observed_center_bin (d : X → Bool) (f : RegularPath X)
    (b : d (f.val 0) = true) {T l r : ℝ} (hT : 0 ≤ T) :
    (seek T 0 (observeReg d f) false<T ∧ seek T 0 (observeReg d f) false∈Ioc l r) ↔
    ∃ n : ℕ,wholeMovie f∈colorStop d n ∧
      (blockClock n (wholeMovie f)).1<T ∧ (blockClock n (wholeMovie f)).1∈Ioc l r := by
  by_cases h : wholeMovie f∈stoppedUnion d
  · obtain ⟨n,hn⟩:=mem_iUnion.mp h
    have p : n≠0 := by
      rintro rfl
      change d (f.val 0)=false at hn
      simp_all
    let s := (blockClock n (wholeMovie f)).1
    obtain ⟨_,sp,exit,pre,_⟩:=literal_blockClock n d f hn
    have clock := clipped_color_exit d f hT (sp.mpr (Nat.zero_lt_of_ne_zero p)) exit pre
    rw [clock]
    constructor
    · rintro ⟨lt,bin⟩
      have sT := (min_lt_iff.mp lt).resolve_left (lt_irrefl _)
      rw [min_eq_right sT.le] at bin
      exact ⟨n,hn,sT,bin⟩
    · rintro ⟨j,hj,lt,bin⟩
      have eq : n=j := by
        by_contra ne
        exact Set.disjoint_left.mp (colorStop_disjoint (X:=X) d ne) hn hj
      subst j
      rw [min_eq_right lt.le]
      exact ⟨lt,bin⟩
  · have stays := (default_iff_never_departs d f).mp h
    rw [cap_default d f T stays]
    simp only [lt_self_iff_false,false_and,false_iff,not_exists]
    exact fun n g => h (mem_iUnion.mpr ⟨n,g.1⟩)

omit [Fintype X] in
omit [DecidableEq X] in
theorem observed_center_bin_meas [Finite X] (d : X → Bool) (T l r : ℝ) :
    MeasurableSet {f : RegularPath X | seek T 0 (observeReg d f) false<T ∧
      seek T 0 (observeReg d f) false∈Ioc l r} := by
  let : Fintype X := Fintype.ofFinite X
  have h : Measurable (fun f : RegularPath X=>seek T (0:ℝ) (observeReg d f) false) :=
    seek_meas T measurable_const (observeReg_meas d) false
  exact (measurableSet_lt h measurable_const).inter (measurableSet_Ioc.preimage h)

/-- Centered bin test requiring both flanks and a first exit time in the chosen interval below
the horizon. -/
def centeredGate (d : X → Bool) (k : ℕ) (u v z T H l r : ℝ) (closed : Bool)
    (f : RegularPath X) : Prop :=
  let s := seek H 0 (observeReg d f) false
  pastRay 0 f∈leftFlank d k u v z T closed ∧ s<H ∧ s∈Ioc l r ∧
    wholeMovie (timeShift s f)∈rightFlank d k u v z T closed

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- Centered, actual both-flank bin, with no dependence of the post-flank
mark on the central clock conditional on the stopped ray+itinerary. The
outward left selector is at entrance; the right one at the real exit. -/
theorem centeredGate_exact (d : X → Bool) (k : ℕ) (u v z T H l r : ℝ) (closed : Bool)
    (hH : 0 ≤ H) (f : RegularPath X) (b : d (f.val 0) = true) :
    centeredGate d k u v z T H l r closed f ↔
    pastRay 0 f∈leftFlank d k u v z T closed ∧
    ∃ n : ℕ,wholeMovie f∈colorStop d n ∧
      (blockClock n (wholeMovie f)).1<H ∧ (blockClock n (wholeMovie f)).1∈Ioc l r ∧
      (blockClock n (wholeMovie f)).2∈rightFlank d k u v z T closed := by
  unfold centeredGate
  apply and_congr_right
  intro _
  let s := seek H 0 (observeReg d f) false
  have e := observed_center_bin d f b (l:=l) (r:=r) hH
  have seek_eq (n : ℕ) (hn : wholeMovie f∈colorStop d n)
      (lt : (blockClock n (wholeMovie f)).1<H) :
      s=(blockClock n (wholeMovie f)).1 := by
    have p : n≠0 := by
      rintro rfl
      change d (f.val 0)=false at hn
      simp_all
    obtain ⟨_,sp,exit,pre,_⟩:=literal_blockClock n d f hn
    exact (clipped_color_exit d f hH (sp.mpr
      (Nat.zero_lt_of_ne_zero p)) exit pre).trans (min_eq_right lt.le)
  constructor
  · rintro ⟨cap,bin,fr⟩
    obtain ⟨n,hn,lt,net⟩:=e.mp ⟨cap,bin⟩
    have eq := seek_eq n hn lt
    have tail := (literal_blockClock n d f hn).2.2.2.2
    rw [←eq] at tail
    exact ⟨n,hn,lt,net,tail ▸ fr⟩
  · rintro ⟨n,hn,lt,bin,fr⟩
    obtain ⟨cap,just⟩:=e.mpr ⟨n,hn,lt,bin⟩
    have eq := seek_eq n hn lt
    have tail := (literal_blockClock n d f hn).2.2.2.2
    rw [←eq] at tail
    exact ⟨cap,just,tail ▸ fr⟩


/-- Measurable event on the *pair of actual Palm rays*, not an assumed
intensity model: explicit sums of microscopic holds, both real
complete visit words, clipped exits rejected. -/
def centerPostBin (d : X → Bool) (k : ℕ) (u v z T H l r : ℝ) (closed : Bool) :
    Set (PositiveRay X) :=
  ⋃ n : ℕ,colorStop d n ∩ (blockClock n ⁻¹' ((Iio H ∩ Ioc l r) ×ˢ rightFlank d k u v z T closed))

/-- Ray pairs with a matching past flank and a post-entrance movie in the center bin. -/
def palmBin (d : X → Bool) (e : X) (k : ℕ) (u v z T H l r : ℝ) (closed : Bool) :
    Set (RayPair X) :=
  leftFlank d k u v z T closed ×ˢ (extendZero e ⁻¹' centerPostBin d k u v z T H l r closed)

theorem centerPostBin_meas (d : X → Bool) (k : ℕ) (u v z T H l r : ℝ) (closed : Bool)
    (hv : 0 ≤ v) (hz : 0 ≤ z) : MeasurableSet (centerPostBin d k u v z T H l r closed) :=
  MeasurableSet.iUnion fun n=>(colorStop_meas d n).inter
    (((measurableSet_Iio.inter measurableSet_Ioc).prod
      (rightFlank_meas d k u v z T closed hv hz)).preimage
    (blockClock_meas n))

theorem palmBin_meas (d : X → Bool) (e : X) (k : ℕ) (u v z T H l r : ℝ) (closed : Bool)
    (hv : 0 ≤ v) (hz : 0 ≤ z) : MeasurableSet (palmBin d e k u v z T H l r closed) :=
  (leftFlank_meas d k u v z T closed hv hz).prod
    ((centerPostBin_meas d k u v z T H l r closed hv hz).preimage (extendZero_meas e))

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem centered_to_palm (d : X → Bool) (k : ℕ) (u v z T H l r : ℝ) (closed : Bool)
    (hH : 0 ≤ H) (f : RegularPath X) (a : ℝ) (x e : X)
    (stepIn : Jump f x e a) (arrived : d e = true) :
    centeredGate d k u v z T H l r closed (timeShift a f) ↔
      bothRay a f∈palmBin d e k u v z T H l r closed := by
  have pin : d ((timeShift a f).val 0)=true := by simpa [timeShift,translatePath,stepIn.2.1]
  rw [centeredGate_exact d k u v z T H l r closed hH _ pin]
  have pp : pastRay 0 (timeShift a f)=pastRay a f := by
    funext q
    change f.val ((q.val+0)+a)=f.val (q.val+a)
    rw [add_zero]
  rw [pp]
  simp only [palmBin,centerPostBin,bothRay,mem_prod,mem_preimage,
    C195.RawStopped.postRay_extend_actual f a e stepIn.2.1,mem_iUnion,mem_inter_iff,mem_Iio]
  exact and_congr_right (fun _=>exists_congr fun n=>by tauto)

/-- Only fixed coordinates of the restricted Boolean movie are needed
when the entrance time is specified. Negative values are always just
window extensions; the stopped visit reads only interior samples. -/
def movieView (W : ℝ) (m : Icc 0 W → Bool) : Film := bandView 0 W m

/-- Test a finite movie at a fixed center by reading both flanks and binning the waiting time. -/
def fixedCenterBin (W a : ℝ) (m : Icc 0 W → Bool)
    (k : ℕ) (u v z T H l r : ℝ) (closed : Bool) : Prop :=
  let g := movieView W m
  let s := seek H 0 (fun t=>g (a+t)) false
  hits T (fun t=>g (a-t)) 0 false (exteriorWord u v z closed k) ∧
  s<H ∧ s∈Ioc l r ∧
  hits T (fun t=>g (a+s+t)) 0 false (exteriorWord u v z closed k)

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem fixed_window_projection (d : X → Bool) (k : ℕ) (u v z T H l r W a : ℝ) (closed : Bool)
    (hT : 0 ≤ T) (hH : 0 ≤ H) (left : T ≤ a) (centerRoom : a + H ≤ W) (flankRoom : a + r + T ≤ W)
    (f : RegularPath X) (x e : X) (in' : Jump f x e a) (arrived : d e = true) :
    fixedCenterBin W a (readWindow d 0 W f.val) k u v z T H l r closed ↔
      bothRay a f∈palmBin d e k u v z T H l r closed := by
  have eq (t : ℝ) (t0 : 0≤t) (tW : t≤W) :
      movieView W (readWindow d 0 W f.val) t=d (f.val t) := by
    simp [movieView,bandView,readWindow,t0,tW]
  let g := movieView W (readWindow d 0 W f.val)
  change ∀ t, 0≤t → t≤W → g t=d (f.val t) at eq
  have equality : seek H 0 (fun t=>g (a+t)) false=seek H 0 (observeReg d
    (timeShift a f)) false := by
    apply seek_region
    intro t t0 tH
    change g (a+t)=d (f.val (t+a))
    rw [eq _ (by linarith) (by linarith),add_comm]
  let s := seek H 0 (observeReg d (timeShift a f)) false
  have ls : pastRay 0 (timeShift a f)∈leftFlank d k u v z T closed ↔
      hits T (fun t=>g (a-t)) 0 false (exteriorWord u v z closed k) := by
    rw [leftFlank_literal d k u v z T closed hT (timeShift a f) 0]
    apply hits_local _ _ hT
    intro t t0 tT
    change d (f.val (0-t+a))=g (a-t)
    rw [eq _ (by linarith) (by linarith)]
    exact congrArg (d ∘ f.val) (by ring)
  have rs (rbound : s∈Ioc l r) : wholeMovie (timeShift s
    (timeShift a f))∈rightFlank d k u v z T closed ↔
      hits T (fun t=>g (a+s+t)) 0 false (exteriorWord u v z closed k) := by
    rw [rightFlank_literal d k u v z T closed hT (timeShift a f) s]
    apply hits_local _ _ hT
    intro t t0 tT
    have s0 : 0≤s := seek_floor H 0 hH (observeReg d (timeShift a f)) false
    change d (f.val (s+t+a))=g (a+s+t)
    rw [eq _ (by linarith) (by linarith [rbound.2])]
    exact congrArg (d ∘ f.val) (by ring)
  rw [←centered_to_palm d k u v z T H l r closed hH f a x e in' arrived]
  change (hits T (fun t=>g (a-t)) 0 false (exteriorWord u v z closed k) ∧
    seek H 0 (fun t=>g (a+t)) false<H ∧ seek H 0 (fun t=>g (a+t)) false∈Ioc l r ∧
    hits T (fun t=>g (a+seek H 0 (fun t=>g (a+t)) false+t)) 0 false (exteriorWord u v z closed k)) ↔
    (pastRay 0 (timeShift a f)∈leftFlank d k u v z T closed ∧ s<H ∧ s∈Ioc l r ∧
      wholeMovie (timeShift s (timeShift a f))∈rightFlank d k u v z T closed)
  rw [equality,←ls]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact and_congr_right (fun h=>(rs h).symm)


omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- Both §3.3 bins fit the shortened printed physical window W'=W−w/2.
The outer cap for the central seek is after every point of either bin,
even when the right bin's last point is the upper allowed endpoint. -/
theorem manuscript_short_window_bins (d : X → Bool) (k : ℕ)
    (u v z b w s a : ℝ) (closed : Bool)
    (hL : 0 < reach k v z) (hb : 0 ≤ b) (hs : 0 < s) (width : s ≤ w / 2)
    (anchor : a ∈ Ioc (reach k v z) (reach k v z + u))
    (f : RegularPath X) (x e : X) (in' : Jump f x e a) (arrived : d e = true) :
    let L:=reach k v z
    let W':=2*L+u+b+w-w/2
    let H:=b+w/2+L
    (fixedCenterBin W' a (readWindow d 0 W' f.val) k u v z L H (b-s) b closed ↔
      bothRay a f∈palmBin d e k u v z L H (b-s) b closed) ∧
    (fixedCenterBin W' a (readWindow d 0 W' f.val) k u v z L H b (b+s) closed ↔
      bothRay a f∈palmBin d e k u v z L H b (b+s) closed) := by
  intro L W' H
  change 0<L at hL
  change a∈Ioc L (L+u) at anchor
  have H0 : 0≤H := by dsimp [H];linarith
  have Hcover : a+H≤W' := by dsimp [H,W'];linarith [anchor.2]
  constructor
  · exact fixed_window_projection d k u v z L H (b-s) b W' a closed hL.le H0 anchor.1.le
      Hcover (by dsimp [W'];linarith [anchor.2]) f x e in' arrived
  · exact fixed_window_projection d k u v z L H b (b+s) W' a closed hL.le H0 anchor.1.le
      Hcover (by dsimp [W'];linarith [anchor.2]) f x e in' arrived

omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- Explicit medium-independent physical spacings: no two accepted
entrances can be separated by at most u. Other microscopic or even
other visible crossings between the two do not affect the argument. -/
theorem accepted_centers_separated (d : X → Bool) (f : RegularPath X)
    (k : ℕ) (u v z T : ℝ) (closed : Bool) {a b : ℝ} (ab : a < b)
    (first : d (f.val a) = true) (left : pastRay b f ∈ leftFlank d k u v z T closed) :
    u<b-a := by
  have form : ∃ tail,exteriorWord u v z closed k=
      (v,if closed then Ioc u v else Ioo u v)::tail := by cases k <;> exact ⟨_,rfl⟩
  obtain ⟨tail,w⟩:=form
  let p := outwardPast d (pastRay b f)
  change hits T p 0 false (exteriorWord u v z closed k) at left
  rw [w] at left
  let s := seek T 0 p true
  change s<T ∧ s-0∈(if closed then Ioc u v else Ioo u v) ∧ _ at left
  have lo : u<s := by
    have h := left.2.1
    cases closed <;> simpa using h.1
  by_contra! gap
  obtain ⟨q,aq,qq⟩:=right_obs d f a
  obtain ⟨r,hr,rr⟩ := exists_rat_btwn (show max 0
    (b-q)<b-a from max_lt_iff.mpr ⟨sub_pos.mpr ab,by linarith⟩)
  have r0 : 0<(r:ℝ) := (le_max_left _ _).trans_lt hr
  have d' : d (f.val (b-(r:ℝ)))=true := (qq _
    (by linarith) (by linarith [lt_of_le_of_lt (le_max_right 0 (b-q)) hr])).trans first
  have pr : probe T 0 p true r=(r:ℝ) := by
    unfold probe
    apply ite_eq_left
    refine ⟨r0.le,rr.trans (lt_trans (gap.trans_lt lo) left.1),r0,?_⟩
    simpa [p,outwardPast,r0,pastRay,sub_eq_add_neg,add_comm] using d'
  have lb : BddBelow (Set.range (probe T 0 p true)) := by
    refine ⟨min 0 T,?_⟩
    rintro _ ⟨j,rfl⟩
    unfold probe
    split
    · rename_i z'
      exact (min_le_left ..).trans z'.1
    · exact min_le_right _ _
  have small : s≤(r:ℝ) := (ciInf_le lb r).trans_eq pr
  linarith

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem guarded_movie_center_unique [Finite X] (d : X → Bool) (f : RegularPath X)
    (k : ℕ) (u v z T L : ℝ) (closed : Bool) {a b : ℝ}
    (ar : a ∈ Ioc L (L + u)) (br : b ∈ Ioc L (L + u))
    (aB : d (f.val a) = true) (bB : d (f.val b) = true)
    (aleft : pastRay a f ∈ leftFlank d k u v z T closed)
    (bleft : pastRay b f ∈ leftFlank d k u v z T closed) : a=b := by
  classical
  let : Fintype X := Fintype.ofFinite X
  rcases lt_trichotomy a b with lt|eq|gt
  · have h:=accepted_centers_separated d f k u v z T closed lt aB bleft
    linarith [ar.1,br.2]
  · exact eq
  · have h:=accepted_centers_separated d f k u v z T closed gt bB aleft
    linarith [br.1,ar.2]

variable (C : StationaryRates X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : rawHiddenLaw C (P.map Subtype.val))

include law in
theorem actual_unit_selected_bin_count (d : X → Bool) (k : ℕ) (u v z T H l r : ℝ)
    (closed : Bool) (hH : 0 ≤ H) (hv : 0 ≤ v) (hz : 0 ≤ z) (x e : X) (be : d e = true) :
    twoIntensity C P law x e (palmBin d e k u v z T H l r closed)=
      ∫⁻ f,((jumpSet f x e ∩ {a|centeredGate d k u v z T H l r closed
        (timeShift a f)}).ncard:ℝ≥0∞) ∂P := by
  rw [twoIntensity_apply C P law x e (palmBin_meas d e k u v z T H l r closed hv hz)]
  apply lintegral_congr
  intro f
  congr 2
  ext a
  constructor
  · rintro ⟨j,g⟩
    exact ⟨j,(centered_to_palm d k u v z T H l r closed hH f a x e j.2 be).mpr g⟩
  · rintro ⟨j,g⟩
    exact ⟨j,(centered_to_palm d k u v z T H l r closed hH f a x e j.2 be).mp g⟩

include law in
theorem concrete_palm_bin_factor (d : X → Bool) (k : ℕ) (u v z T H l r : ℝ)
    (closed : Bool) (x e : X) (flow : 0 < C.π x * C.rate x e)
    (hv : 0 ≤ v) (hz : 0 ≤ z) :
    twoIntensity C P law x e (palmBin d e k u v z T H l r closed)=
      ENNReal.ofReal (C.π x*C.rate x e) *
        (beforePin C P x (leftFlank d k u v z T closed) *
          postPin C P e (centerPostBin d k u v z T H l r closed)) := by
  let _ : IsProbabilityMeasure (rawPin C P e) :=
      pin_probability C P law e (dest_positive C x e flow)
  let _ : IsProbabilityMeasure (afterPin C P e) := by unfold afterPin;infer_instance
  rw [actual_two_sided_palm C P law x e flow,smul_apply,smul_eq_mul,palmBin,Measure.prod_prod,
    ←Measure.map_apply (extendZero_meas e) (centerPostBin_meas d k u v z T H l r closed hv hz),
    afterPin_extend C P e]

include law in
theorem concrete_zero_bin (d : X → Bool) (k : ℕ) (u v z T H l r : ℝ)
    (closed : Bool) (x e : X) (zero : C.π x * C.rate x e = 0) :
    twoIntensity C P law x e (palmBin d e k u v z T H l r closed)=0 := by
  simp [twoIntensity_zero C P law x e zero]

end C195.ActualFlank
