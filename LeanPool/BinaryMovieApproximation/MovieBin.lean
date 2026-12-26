/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.ActualFlank

/-! Supports the binary-movie formalization, beginning with `varying_seek_meas`. -/

@[expose] public section
noncomputable section
namespace C195.MovieBin
open Set Filter MeasureTheory
open A62U12.Path A62U12.Ideal U12B145 U12B176 U12B179 U12B184
open C195.RawDirectedCount C195.PalmAllocation C195.RawPalm C195.RawFirst
open C195.RawStopped C195.TwoPalm C195.ActualFlank
open scoped Topology ENNReal NNReal





variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
/-- Both caps and starting times are measurable arguments, while the
rational evaluation point is fixed in every coordinate of the test. -/
theorem varying_seek_meas {Z : Type*} [MeasurableSpace Z]
    {T a : Z → ℝ} {m : Z → Film} (mT : Measurable T) (ma : Measurable a) (mm : Measurable m) (b :
      Bool) :
    Measurable (fun x=>seek (T x) (a x) (m x) b) := by
  apply Measurable.iInf
  intro q
  apply Measurable.ite _ measurable_const mT
  exact (MeasurableSet.const _).inter ((measurableSet_lt measurable_const mT).inter
    ((measurableSet_lt ma measurable_const).inter
    (measurableSet_eq_fun ((measurable_pi_apply (q:ℝ)).comp mm) measurable_const)))

open scoped Classical in
theorem varying_hits_meas {Z : Type*} [MeasurableSpace Z]
    {T a : Z → ℝ} {m : Z → Film} (mT : Measurable T) (ma : Measurable a) (mm : Measurable m)
    (b : Bool) (l : List Band) (vl : validWord l) :
    MeasurableSet {x | hits (T x) (m x) (a x) b l} := by
  induction l generalizing a b with
  | nil => exact MeasurableSet.univ
  | cons q l ih =>
    have ms:=varying_seek_meas mT ma mm (!b)
    exact (measurableSet_lt ms mT).inter (((vl q List.mem_cons_self).2.preimage (ms.sub ma)).inter
      ((measurableSet_le (ms.sub ma) measurable_const).inter (ih ms (!b) (fun p hp=>vl p
        (List.mem_cons_of_mem _ hp)))))

open scoped Classical in
/-- A right- or left-constant germ carrying the point's value is enough
for comparing rational scans across a real translation. -/
def Sided (m : Film) : Prop :=
  ∀ x : ℝ,(∃ r>x,∀ t,x<t→t<r→m t=m x) ∨ (∃ l<x,∀ t,l<t→t<x→m t=m x)

open scoped Classical in
omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem sided_forward [Finite X] (d : X → Bool) (f : RegularPath X) (s : ℝ) :
    Sided (fun t=>d (f.val (s+t))) := by
  let : Fintype X := Fintype.ofFinite X
  intro t
  obtain ⟨r,tr,h⟩:=right_obs d f (s+t)
  exact Or.inl ⟨r-s,by linarith,fun q tq qr=>h (s+q) (by linarith) (by linarith)⟩

open scoped Classical in
omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem sided_backward (d : X → Bool) (f : RegularPath X) (s : ℝ) :
    Sided (fun t=>d (f.val (s-t))) := by
  intro t
  obtain ⟨r,tr,h⟩:=right_obs d f (s-t)
  exact Or.inr ⟨s-r,by linarith,fun q tq qr=>h (s-q) (by linarith) (by linarith)⟩

open scoped Classical in
theorem side_translate {m : Film} (hm : Sided m) (s : ℝ) : Sided (fun t=>m (s+t)) := by
  intro t
  rcases hm (s+t) with ⟨r,tr,h⟩|⟨l,lt,h⟩
  · exact Or.inl ⟨r-s,by linarith,fun q tq qr=>h (s+q) (by linarith) (by linarith)⟩
  · exact Or.inr ⟨l-s,by linarith,fun q tq qr=>h (s+q) (by linarith) (by linarith)⟩

open scoped Classical in
/-- Candidate hit times after `a` and before `T`, with `T` adjoined as sentinel. -/
def seen (T a : ℝ) (m : Film) (y : Bool) : Set ℝ :=
  insert T {t | a<t ∧ t<T ∧ m t=y}

open scoped Classical in
theorem seen_ne (T a : ℝ) (m : Film) (y : Bool) : (seen T a m y).Nonempty :=
  ⟨T,mem_insert _ _⟩

open scoped Classical in
theorem seen_bdd (T a : ℝ) (m : Film) (y : Bool) : BddBelow (seen T a m y) := by
  refine ⟨min a T,?_⟩
  intro t ht
  rcases mem_insert_iff.mp ht with rfl|h
  · exact min_le_right _ _
  · exact (min_le_left _ _).trans h.1.le

open scoped Classical in
theorem probe_bdd (T a : ℝ) (m : Film) (y : Bool) : BddBelow (Set.range (probe T a m y)) := by
  refine ⟨min 0 T,?_⟩
  rintro _ ⟨q,rfl⟩
  unfold probe
  split
  · rename_i h
    exact (min_le_left _ _).trans h.1
  · exact min_le_right _ _

open scoped Classical in
theorem real_seek {T a : ℝ} {m : Film} (a0 : 0 ≤ a) (hm : Sided m) (b : Bool) :
    seek T a m b=sInf (seen T a m b) := by
  apply le_antisymm
  · apply le_csInf (seen_ne ..)
    intro x hx
    rcases mem_insert_iff.mp hx with eq|h
    · subst x
      have e : probe T a m b (-1:ℚ)=T := by norm_num [probe]
      exact (ciInf_le (probe_bdd ..) _).trans_eq e
    · apply le_of_forall_gt
      intro y xy
      have hit : ∃ q : ℚ,a<(q:ℝ) ∧ (q:ℝ)<T ∧ (q:ℝ)<y ∧ m q=b := by
        rcases hm x with ⟨r,xr,hr⟩|⟨l,lx,hl⟩
        · obtain ⟨q,xq,qu⟩:=exists_rat_btwn (lt_min (lt_min h.2.1 xy) xr)
          obtain ⟨⟨qT,qy⟩,qr⟩:=lt_min_iff.mp qu |>.imp lt_min_iff.mp id
          exact ⟨q,h.1.trans xq,qT,qy,(hr q xq qr).trans h.2.2⟩
        · obtain ⟨q,lo,qx⟩:=exists_rat_btwn (max_lt_iff.mpr ⟨h.1,lx⟩)
          have lq := lt_of_le_of_lt (le_max_right a l) lo
          exact ⟨q,lt_of_le_of_lt (le_max_left a l) lo,qx.trans h.2.1,qx.trans xy,(hl q lq qx).trans
            h.2.2⟩
      obtain ⟨q,aq,qT,qy,qm⟩:=hit
      have pr : probe T a m b q=(q:ℝ) := ite_eq_left ⟨a0.trans aq.le,qT,aq,qm⟩
      exact (ciInf_le (probe_bdd ..) q).trans_lt (pr ▸ qy)
  · apply le_ciInf
    intro q
    apply csInf_le (seen_bdd ..)
    unfold probe
    split
    · rename_i h
      exact mem_insert_of_mem _ ⟨h.2.2.1,h.2.1,h.2.2.2⟩
    · exact mem_insert _ _

open scoped Classical in
theorem seek_translate {T a s : ℝ} {m : Film} (a0 : 0 ≤ a) (sa : 0 ≤ s + a)
    (hm : Sided m) (b : Bool) :
    seek (s+T) (s+a) m b=s+seek T a (fun t=>m (s+t)) b := by
  rw [real_seek sa hm,real_seek a0 (side_translate hm s)]
  apply le_antisymm
  · have lower : sInf (seen (s+T) (s+a) m b)-s≤sInf (seen T a (fun t=>m (s+t)) b) := by
      apply le_csInf (seen_ne ..)
      intro t ht
      have mem : s+t∈seen (s+T) (s+a) m b := by
        rcases mem_insert_iff.mp ht with rfl|h
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ ⟨by linarith [h.1],by linarith [h.2.1],h.2.2⟩
      linarith [csInf_le (seen_bdd ..) mem]
    linarith
  · apply le_csInf (seen_ne ..)
    intro t ht
    have mem : t-s∈seen T a (fun t=>m (s+t)) b := by
      rcases mem_insert_iff.mp ht with eq|h
      · rw [show t-s=T by linarith]
        exact mem_insert _ _
      · exact mem_insert_of_mem _
          ⟨by linarith [h.1],by linarith [h.2.1],by simpa [show s+(t-s)=t by ring] using h.2.2⟩
    linarith [csInf_le (seen_bdd ..) mem]

open scoped Classical in
theorem hits_translate {T a s : ℝ} {m : Film} (a0 : 0 ≤ a) (sa : 0 ≤ s + a) (aT : a ≤ T)
    (hm : Sided m) (b : Bool) (l : List Band) :
    hits (s+T) m (s+a) b l ↔ hits T (fun t=>m (s+t)) a b l := by
  induction l generalizing a b with
  | nil => rfl
  | cons q l ih =>
    let j := seek T a (fun t=>m (s+t)) (!b)
    have j0 : a≤j := seek_floor T a aT _ _
    simp only [hits,seek_translate a0 sa hm]
    change (s+j<s+T ∧ (s+j)-(s+a)∈q.2 ∧ (s+j)-(s+a)≤q.1 ∧
      hits (s+T) m (s+j) (!b) l) ↔ (j<T ∧ j-a∈q.2 ∧ j-a≤q.1 ∧
      hits T (fun t=>m (s+t)) j (!b) l)
    rw [add_lt_add_iff_left,show (s+j)-(s+a)=j-a by ring]
    apply and_congr_right
    intro jT
    rw [ih (a0.trans j0) (by linarith) jT.le (!b)]


open scoped Classical in
/-- Reflect the film’s time coordinate about the midpoint of a window of width `W`. -/
def mirror (W : ℝ) (m : Film) : Film := fun t=>m (W-t)
open scoped Classical in
theorem mirror_meas (W : ℝ) : Measurable (mirror W) :=
  Measurable.of_eval (fun q=>measurable_pi_apply (W-q))

open scoped Classical in
/-- Absolute-time movie bin with a backward flank, binned central wait and forward flank. -/
def AbsoluteBin (W a : ℝ) (m : Icc 0 W → Bool)
    (k : ℕ) (u v z T H l r : ℝ) (closed : Bool) : Prop :=
  let g := movieView W m
  let j := seek (a+H) a g false
  hits (W-a+T) (mirror W g) (W-a) false (exteriorWord u v z closed k) ∧
    j<a+H ∧ j-a∈Ioc l r ∧
    hits (j+T) g j false (exteriorWord u v z closed k)

open scoped Classical in
theorem absolute_bin_meas {W : ℝ} {a : (Icc 0 W → Bool) → ℝ} (ma : Measurable a)
    (k : ℕ) (u v z T H l r : ℝ) (closed : Bool) (hv : 0 ≤ v) (hz : 0 ≤ z) :
    MeasurableSet {m | AbsoluteBin W (a m) m k u v z T H l r closed} := by
  let g := movieView W
  have mg : Measurable g := bandView_meas ..
  let R : (Icc 0 W→Bool)→ℝ := fun m => a m+H
  have mR : Measurable R := ma.add_const _
  let j : (Icc 0 W→Bool)→ℝ := fun m=>seek (R m) (a m) (g m) false
  have mj : Measurable j := varying_seek_meas mR ma mg false
  have back : Measurable (fun m : Icc 0 W→Bool=>W-a m) := ma.const_sub _
  have ok := exteriorWord_valid u hv hz closed k
  exact (varying_hits_meas (back.add_const T) back ((mirror_meas W).comp mg) false _ ok).inter
    ((measurableSet_lt mj mR).inter
      ((measurableSet_Ioc.preimage (mj.sub ma)).inter
        (varying_hits_meas (mj.add_const T) mj mg false _ ok)))

open scoped Classical in
omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem read_view (d : X → Bool) (f : RegularPath X) {W t : ℝ} (t0 : 0 ≤ t) (tW : t ≤ W) :
    movieView W (readWindow d 0 W f.val) t=d (f.val t) := by
  simp [movieView,bandView,readWindow,t0,tW]

open scoped Classical in
omit [DecidableEq X] [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- The measurable absolute-coordinate test equals the centered test
on actual paths, even when the center or exit has irrational time. -/
theorem absolute_tagged_equiv [Finite X] (d : X → Bool) (f : RegularPath X)
    (W a : ℝ) (k : ℕ) (u v z T H l r : ℝ) (closed : Bool)
    (hT : 0 ≤ T) (hH : 0 ≤ H) (left : T ≤ a) (centerRoom : a + H ≤ W) (flankRoom : a + r + T ≤ W) :
    AbsoluteBin W a (readWindow d 0 W f.val) k u v z T H l r closed ↔
      fixedCenterBin W a (readWindow d 0 W f.val) k u v z T H l r closed := by
  classical
  let := Fintype.ofFinite X
  let g:=movieView W (readWindow d 0 W f.val)
  let m:=observeReg d f
  let s:=seek H 0 (fun t=>g (a+t)) false
  let j:=seek (a+H) a g false
  have a0 := hT.trans left
  have aW : a≤W := by linarith
  have mg (t : ℝ) (ht : 0≤t) (hw : t≤W) : g t=m t := read_view d f ht hw
  have fm : Sided m := by
    change Sided (fun t=>d (f.val t))
    simpa only [zero_add] using sided_forward d f 0
  have rwj : j=a+s := by
    have ea : seek (a+H) a g false=seek (a+H) a m false :=
      seek_region false (fun t lo hi=>mg t (a0.trans lo.le) (hi.le.trans centerRoom))
    have er : seek H 0 (fun t=>g (a+t)) false=seek H 0 (fun t=>m (a+t)) false :=
      seek_region false (fun t lo hi=>mg _ (by linarith) (by linarith))
    have tr := seek_translate (T:=H) (a:=0) (s:=a) le_rfl (by simpa) fm false
    simpa [j,s,ea,er] using tr
  have s0 : 0≤s := seek_floor H 0 hH _ _
  let back:=W-a
  let ls:=exteriorWord u v z closed k
  have lread : hits (back+T) (mirror W g) back false ls ↔
      hits T (fun t=>g (a-t)) 0 false ls := by
    have G (t : ℝ) (low : back<t) (high : t<back+T) : mirror W g t=mirror W m t :=
      mg _ (by dsimp [back] at low high;linarith) (by dsimp [back] at low high;linarith)
    rw [hits_local _ _ (by linarith) G]
    have side : Sided (mirror W m) := sided_backward d f W
    have tr := hits_translate (T := T) (a := 0) (s := back) le_rfl
      (by dsimp [back]; linarith) hT side false ls
    rw [add_zero] at tr
    rw [tr]
    apply hits_local _ _ hT
    intro t lo hi
    change m (W-(back+t))=g (a-t)
    rw [show W-(back+t)=a-t by dsimp [back];ring,mg _ (by linarith) (by linarith)]
  have rread (bd : s∈Ioc l r) :
      hits (a+s+T) g (a+s) false ls ↔ hits T (fun t=>g (a+s+t)) 0 false ls := by
    have as0 : 0≤a+s := add_nonneg a0 s0
    have up : a+s+T≤W := by linarith [bd.2]
    rw [hits_local _ _ (by linarith) (fun t lo hi=>mg t (as0.trans lo.le) (hi.le.trans up))]
    have tr := hits_translate (T:=T) (a:=0) (s:=a+s) le_rfl (by simpa using as0) hT fm false ls
    rw [add_zero] at tr
    rw [tr]
    apply hits_local _ _ hT
    intro t lo hi
    exact (mg _ (by linarith) (by linarith)).symm
  change (hits (back+T) (mirror W g) back false ls ∧ j<a+H ∧ j-a∈Ioc l r ∧
    hits (j+T) g j false ls) ↔ (hits T (fun t=>g (a-t)) 0 false ls ∧ s<H ∧ s∈Ioc l r ∧
    hits T (fun t=>g (a+s+t)) 0 false ls)
  rw [rwj,lread,add_lt_add_iff_left,add_sub_cancel_left]
  exact and_congr_right (fun _=>and_congr_right (fun _=>and_congr_right rread))

open scoped Classical in
/-- First sought true observation after the left guard time, capped at the window end. -/
def guessedCenter (W L : ℝ) (m : Icc 0 W → Bool) : ℝ := seek W L (movieView W m) true

open scoped Classical in
theorem guessedCenter_meas (W L : ℝ) : Measurable (guessedCenter W L) :=
  seek_meas W measurable_const (bandView_meas ..) true

open scoped Classical in
/-- The untagged finite Boolean movie event. The first red after the
deterministic anchor is the only candidate. No variable-time
evaluation of a movie appears in this definition. -/
def OrdinaryBin (W L : ℝ) (k : ℕ) (u v z T H l r : ℝ) (closed : Bool) : Set (Icc 0 W→Bool) :=
  {m | movieView W m L=false ∧ guessedCenter W L m∈Ioc L (L+u) ∧ guessedCenter W L m<W ∧
    AbsoluteBin W (guessedCenter W L m) m k u v z T H l r closed}

open scoped Classical in
theorem ordinaryBin_meas (W L : ℝ) (k : ℕ) (u v z T H l r : ℝ) (closed : Bool)
    (hv : 0 ≤ v) (hz : 0 ≤ z) : MeasurableSet (OrdinaryBin W L k u v z T H l r closed) :=
  (measurableSet_eq_fun ((measurable_pi_apply L).comp (bandView_meas 0 W)) measurable_const).inter
    ((measurableSet_Ioc.preimage (guessedCenter_meas W L)).inter
      ((measurableSet_lt (guessedCenter_meas W L) measurable_const).inter
        (absolute_bin_meas (guessedCenter_meas W L) k u v z T H l r closed hv hz)))


open scoped Classical in
omit [DecidableEq X] [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem actual_first_color [Finite X] (d : X → Bool) (f : RegularPath X) {L W : ℝ}
    (L0 : 0 ≤ L) (LW : L ≤ W) (start : d (f.val L) = false)
    (seen' : guessedCenter W L (readWindow d 0 W f.val) < W) :
    let a:=guessedCenter W L (readWindow d 0 W f.val)
    L<a ∧ (∃ x e,Jump f x e a ∧ d x=false ∧ d e=true) ∧
    ∀ t∈Ico L a,d (f.val t)=false := by
  classical
  let := Fintype.ofFinite X
  let g:=movieView W (readWindow d 0 W f.val)
  let a:=guessedCenter W L (readWindow d 0 W f.val)
  let F:=timeShift L f
  let c:=fun x=> !(d x)
  have c0 : c (F.val 0)=true := by
    change (!(d (f.val (0+L))))=true
    simp [start]
  have e (t : ℝ) (lt : L<t) (tw : t<W) :
      g t=observeReg d f t := read_view d f (L0.trans lt.le) tw.le
  have R : seek W L g true=seek W L (observeReg d f) true := seek_region true e
  have seenPos : seek W L (observeReg d f) true<W := by
    change seek W L g true<W at seen'
    rwa [R] at seen'
  rw [real_seek L0 (by
      change Sided (fun t=>d (f.val t))
      simpa only [zero_add] using sided_forward d f 0) true] at seenPos
  obtain ⟨j,hj,jW⟩:=exists_lt_of_csInf_lt (seen_ne ..) seenPos
  rcases mem_insert_iff.mp hj with eq|h
  · exact (lt_irrefl W (eq ▸ jW)).elim
  · have stopU : wholeMovie F∈stoppedUnion c :=
      (raw_stopped_exhaustion c F).mpr ⟨j-L,sub_nonneg.mpr h.1.le,by
        change (!(d (f.val (j-L+L))))=false
        rw [sub_add_cancel]
        have col : d (f.val j)=true := h.2.2
        simp [col]⟩
    obtain ⟨n,hn⟩:=mem_iUnion.mp stopU
    have pn : 0<n := by
      by_contra! n0
      have z : n=0 := by omega
      subst n
      change c (F.val 0)=false at hn
      simp_all
    let s:=(blockClock n (wholeMovie F)).1
    obtain ⟨_,sp,out,pre,_⟩:=literal_blockClock n c F hn
    have s0 : 0<s := sp.mpr pn
    have outD : d (f.val (L+s))=true := by
      change (!(d (f.val (s+L))))=false at out
      rw [add_comm L s]
      cases D : d (f.val (s+L)) <;> simp [D] at out ⊢
    have earlier (t : ℝ) (ht : t∈Ico L (L+s)) : d (f.val t)=false := by
      have tp := pre (t-L) ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
      change (!(d (f.val (t-L+L))))=true at tp
      rw [sub_add_cancel] at tp
      cases D : d (f.val t) <;> simp [D] at tp ⊢
    have outW : L+s<W := by
      have le : L+s≤j := by
        by_contra! r
        have bad:=earlier j ⟨h.1.le,r⟩
        exact Bool.noConfusion (bad.symm.trans h.2.2)
      exact le.trans_lt jW
    obtain ⟨q,sq,qr⟩:=right_obs d f (L+s)
    have value : a=L+s := by
      change seek W L g true=L+s
      rw [R]
      have sk:=seek_step (m:=observeReg d f) (b:=true) (L0.trans LW) L0
        (show L<L+s by linarith) sq
        (fun t lt ts=>by change d (f.val t)≠true; rw [earlier t ⟨lt.le,ts⟩]; decide)
        (fun t lt tq=> (qr t lt.le tq).trans outD)
      simpa only [min_eq_right LW,min_eq_right outW.le] using sk
    change L<a ∧ (∃ x e,Jump f x e a ∧ d x=false ∧ d e=true) ∧
      (∀ t∈Ico L a,d (f.val t)=false)
    rw [value]
    obtain ⟨p,pa,x,px⟩:=(f.property (L+s)).2
    let q':=max p L
    have qa : q'<L+s := max_lt_iff.mpr ⟨pa,by linarith⟩
    have dx : d x=false := by
      let t:=(q'+(L+s))/2
      have at' : q'<t := by dsimp [t];linarith
      have ta : t<L+s := by dsimp [t];linarith
      exact (congrArg d (px t ((le_max_left _ _).trans_lt at') ta)).symm.trans
        (earlier t ⟨(le_max_right _ _).trans at'.le,ta⟩)
    have ne : x≠f.val (L+s) := by
      intro ne
      rw [ne,outD] at dx
      exact Bool.noConfusion dx
    exact ⟨by linarith,⟨x,f.val (L+s),⟨ne,rfl,p,pa,px⟩,dx,outD⟩,earlier⟩

open scoped Classical in
/-- A false-to-true jump in the guard interval whose paired rays satisfy the Palm bin. -/
def markedCenter (d : X → Bool) (k : ℕ) (u v z T H l r : ℝ) (closed : Bool)
    (f : RegularPath X) (L a : ℝ) : Prop :=
  a∈Ioc L (L+u) ∧ ∃ x e,d x=false ∧ d e=true ∧ Jump f x e a ∧
    bothRay a f∈palmBin d e k u v z T H l r closed

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem a_marked_center_is_detected (d : X → Bool) (k : ℕ) (u v z T H l r W L a : ℝ)
    (closed : Bool) (L0 : 0 ≤ L) (aW : a < W) (f : RegularPath X)
    (h : markedCenter d k u v z T H l r closed f L a) :
    d (f.val L)=false ∧ guessedCenter W L (readWindow d 0 W f.val)=a := by
  obtain ⟨here,x,e,_,de,j,bin⟩:=h
  have lf : pastRay a f∈leftFlank d k u v z T closed := bin.1
  have before (t : ℝ) (ht : t∈Ico L a) : d (f.val t)=false := by
    by_contra bad
    have gap:=accepted_centers_separated d f k u v z T closed ht.2 (Bool.eq_true_of_not_eq_false
      bad) lf
    linarith [here.2,ht.1]
  have La := here.1
  have LW := La.trans aW
  refine ⟨before L ⟨le_rfl,La⟩,?_⟩
  obtain ⟨r,ar,now⟩:=right_obs d f a
  have m : d (f.val a)=true := j.2.1 ▸ de
  have E := seek_step (m:=observeReg d f) (b:=true) (L0.trans LW.le) L0 La ar
    (fun t tl ta=> by change d (f.val t)≠true;rw [before t ⟨tl.le,ta⟩];decide)
    (fun t at' tr=> (now t at'.le tr).trans m)
  unfold guessedCenter
  rw [seek_region (m:=movieView W (readWindow d 0 W f.val)) (n:=observeReg d f) true
    (fun t tl tw=>read_view d f (L0.trans tl.le) tw.le)]
  simpa only [min_eq_right LW.le,min_eq_right aW.le] using E

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem ordinary_actual_bin (d : X → Bool) (k : ℕ) (u v z T H l r W L : ℝ) (closed : Bool)
    (hT : 0 ≤ T) (LT : T ≤ L) (hH : 0 ≤ H) (guard : L + u < W)
    (centralRoom : L + u + H ≤ W) (flankRoom : L + u + r + T ≤ W) (f : RegularPath X) :
    readWindow d 0 W f.val∈OrdinaryBin W L k u v z T H l r closed ↔
      ∃ a,markedCenter d k u v z T H l r closed f L a := by
  let m:=readWindow d 0 W f.val
  have L0:=hT.trans LT
  by_cases LW : L≤W
  · let a := guessedCenter W L m
    change (movieView W m L=false ∧ a∈Ioc L (L+u) ∧ a<W ∧
      AbsoluteBin W a m k u v z T H l r closed) ↔ _
    rw [read_view d f L0 LW]
    constructor
    · rintro ⟨start,where',aw,bin⟩
      obtain ⟨_,⟨x,e,j,dx,de⟩,_⟩:=actual_first_color d f L0 LW start aw
      have kt: T≤a := LT.trans where'.1.le
      have ct : a+H≤W := by linarith [where'.2]
      have fr : a+r+T≤W := by linarith [where'.2]
      exact ⟨a, where', x, e, dx, de, j,
        (fixed_window_projection d k u v z T H l r W a closed hT hH kt ct fr f x e j de).mp
          ((absolute_tagged_equiv d f W a k u v z T H l r closed hT hH kt ct fr).mp bin)⟩
    · rintro ⟨t,h⟩
      have gg := h.1
      have tw:=gg.2.trans_lt guard
      obtain ⟨start,tag⟩:=a_marked_center_is_detected d k u v z T H l r W L t closed L0 tw f h
      change a=t at tag
      rw [tag]
      obtain ⟨where',x,e,dx,de,j,mark⟩:=h
      have kt: T≤t := LT.trans where'.1.le
      have ct : t+H≤W := by linarith [where'.2]
      have fr : t+r+T≤W := by linarith [where'.2]
      exact ⟨start,gg,tw,(absolute_tagged_equiv d f W t k u v z T H l r closed hT hH kt ct fr).mpr
        ((fixed_window_projection d k u v z T H l r W t closed hT hH kt ct fr f x e j de).mpr mark)⟩
  · constructor
    · intro proof
      have aa:=proof.2.1
      have ww:=proof.2.2.1
      exact (LW (aa.1.trans ww).le).elim
    · rintro ⟨a,ha⟩
      exact (LW (ha.1.1.trans (ha.1.2.trans_lt guard)).le).elim


open scoped Classical in
/-- Actual marked directed edge set in a half-open physical interval. -/
def markSites (x e : X) (B : Set (RayPair X)) (a h : ℝ) (f : RegularPath X) : Set ℝ :=
  {t | (t∈Ioc a (a+h) ∧ Jump f x e t) ∧ bothRay t f∈B}

open scoped Classical in
/-- Number of qualifying marked jump sites in the specified interval. -/
def markCount (x e : X) (B : Set (RayPair X)) (a h : ℝ) (f : RegularPath X) : ℝ≥0∞ :=
  (markSites x e B a h f).ncard

open scoped Classical in
omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem markSites_finite [Finite X] (x e : X) (B : Set (RayPair X)) (a h : ℝ) (f : RegularPath X) :
    (markSites x e B a h f).Finite := by
  classical
  let : Fintype X := Fintype.ofFinite X
  by_cases hh : 0<h
  · exact (interval_jump_finite f a (h+1) (by linarith) x e).subset (fun _ g=>by
      exact ⟨⟨g.1.1.1,by linarith [g.1.1.2]⟩,g.1.2⟩)
  · have empty : markSites x e B a h f=∅ := by
      ext t
      simp only [markSites,mem_ofPred_eq,mem_empty_iff_false,iff_false]
      intro g
      linarith [g.1.1.1,g.1.1.2]
    rw [empty]
    exact finite_empty

open scoped Classical in
omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem bothRay_shift (a t : ℝ) (f : RegularPath X) :
    bothRay t (timeShift a f)=bothRay (a+t) f := by
  apply Prod.ext <;> funext q <;>
    change f.val ((q.val+t)+a)=f.val (q.val+(a+t)) <;> exact congrArg f.val (by ring)

open scoped Classical in
omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem markCount_shift [Finite X] (x e : X) (B : Set (RayPair X)) (a t h : ℝ) (f : RegularPath X) :
    markCount x e B t h (timeShift a f)=markCount x e B (a+t) h f := by
  let : Fintype X := Fintype.ofFinite X
  have image : (a+·) '' markSites x e B t h (timeShift a f)=markSites x e B (a+t) h f := by
    ext q
    constructor
    · rintro ⟨s,⟨⟨⟨ts,hi⟩,j⟩,b⟩,rfl⟩
      exact ⟨⟨⟨by linarith,by linarith⟩,U12B182.jump_shift.mp j⟩,
        by simpa only [bothRay_shift] using b⟩
    · rintro ⟨⟨⟨lo,hi⟩,j⟩,b⟩
      have r : a+(q-a)=q := by ring
      refine ⟨q-a,⟨⟨⟨by linarith,by linarith⟩,U12B182.jump_shift.mpr (r.symm ▸ j)⟩,?_⟩,r⟩
      rwa [bothRay_shift,r]
  unfold markCount
  rw [←image,ncard_image_of_injective _ (fun _ _ eq=>add_left_cancel eq)]

open scoped Classical in
omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem markCount_split [Finite X]
    (x e : X) (B : Set (RayPair X)) (a h j : ℝ) (h0 : 0 ≤ h) (j0 : 0 ≤ j)
    (f : RegularPath X) :
    markCount x e B a (h+j) f=markCount x e B a h f+markCount x e B (a+h) j f := by
  classical
  let : Fintype X := Fintype.ofFinite X
  have split : markSites x e B a (h+j) f=markSites x e B a h f∪markSites x e B (a+h) j f := by
    ext t
    simp only [markSites,mem_ofPred_eq,mem_union]
    constructor
    · rintro ⟨⟨⟨lo,hi⟩,p⟩,m⟩
      by_cases part : t≤a+h
      · exact Or.inl ⟨⟨⟨lo,part⟩,p⟩,m⟩
      · exact Or.inr ⟨⟨⟨lt_of_not_ge part,by linarith⟩,p⟩,m⟩
    · rintro (⟨⟨⟨lo,hi⟩,p⟩,m⟩|⟨⟨⟨lo,hi⟩,p⟩,m⟩)
      · exact ⟨⟨⟨lo,by linarith⟩,p⟩,m⟩
      · exact ⟨⟨⟨by linarith,by linarith⟩,p⟩,m⟩
  have dis : Disjoint (markSites x e B a h f) (markSites x e B (a+h) j f) :=
    Set.disjoint_left.mpr (fun _ p q=>q.1.1.1.not_ge p.1.1.2)
  unfold markCount
  rw [split,ncard_union_eq dis (markSites_finite ..) (markSites_finite ..),Nat.cast_add]

variable (C : StationaryRates X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : rawHiddenLaw C (P.map Subtype.val))

open scoped Classical in
include law in
omit [IsProbabilityMeasure P] in
theorem markCount_ae_zero_origin (x e : X) {B : Set (RayPair X)} (mB : MeasurableSet B) (h : ℝ) :
    AEMeasurable (markCount x e B 0 h) P := by
  by_cases h0 : 0<h
  · let D := (fun q : ℝ×RegularPath X=>bothRay q.1 q.2) ⁻¹' B
    have n := raw_marked_edge_count_ae C P law h h0 x e (D:=D) (mB.preimage bothRay_joint_meas)
    apply n.congr
    filter_upwards [raw_no_deterministic_jump C P (pairLaw_of_raw C P law) x e h] with f hf
    unfold markCount
    congr 2
    ext t
    constructor
    · rintro ⟨⟨⟨lo,hi⟩,j⟩,b⟩
      exact ⟨⟨⟨lo,by simpa using hi.le⟩,j⟩,b⟩
    · rintro ⟨⟨⟨lo,hi⟩,j⟩,b⟩
      have neq : t≠h := fun eq=>hf (eq ▸ j)
      exact ⟨⟨⟨lo,by simpa using lt_of_le_of_ne (by simpa using hi) neq⟩,j⟩,b⟩
  · apply (measurable_const (a:=0)).aemeasurable.congr
    apply Filter.Eventually.of_forall
    intro f
    have ep : markSites x e B 0 h f=∅ := by
      ext t
      simp only [markSites,mem_ofPred_eq,mem_empty_iff_false,iff_false]
      intro mk
      linarith [mk.1.1.1,mk.1.1.2]
    simp [markCount,ep]

open scoped Classical in
include law in
theorem markCount_ae (x e : X) {B : Set (RayPair X)} (mB : MeasurableSet B) (a h : ℝ) :
    AEMeasurable (markCount x e B a h) P := by
  have base := markCount_ae_zero_origin C P law x e mB h
  have stat := raw_stationary C P law a
  rw [←stat.map_eq] at base
  apply (base.comp_aemeasurable stat.measurable.aemeasurable).congr
  apply Filter.Eventually.of_forall
  intro f
  simpa only [Function.comp_apply,add_zero] using markCount_shift x e B a 0 h f

open scoped Classical in
include law in
theorem markCount_expected_shift (x e : X) {B : Set (RayPair X)} (mB : MeasurableSet B) (a t h :
    ℝ) :
    (∫⁻ f,markCount x e B (a+t) h f ∂P) = ∫⁻ f,markCount x e B t h f ∂P := by
  simp_rw [←markCount_shift x e B a t h]
  have sta:=raw_stationary C P law a
  have m:=markCount_ae C P law x e mB t h
  rw [←lintegral_map']
  · rw [sta.map_eq]
  · rwa [sta.map_eq]
  · exact sta.measurable.aemeasurable

open scoped Classical in
include law in
theorem markCount_expected_le (x e : X) (B : Set (RayPair X)) (h : ℝ) (h0 : 0 ≤ h) :
    (∫⁻ f,markCount x e B 0 h f ∂P)≤ENNReal.ofReal (C.π x*C.rate x e*h) := by
  rcases h0.eq_or_lt with eq|pos
  · subst h
    have empty (f : RegularPath X) : markSites x e B 0 0 f=∅ := by simp [markSites]
    simp [markCount,empty]
  · rw [←raw_expected_directed_count C P law 0 h pos x e]
    apply lintegral_mono_ae
    filter_upwards [raw_no_deterministic_jump C P (pairLaw_of_raw C P law) x e h] with f hf
    apply Nat.cast_le.mpr
    apply Set.ncard_le_ncard
    · intro t g
      have ne : t≠h := fun eq=>hf (eq ▸ g.1.2)
      exact ⟨⟨g.1.1.1,by simpa using lt_of_le_of_ne (by simpa using g.1.1.2) ne⟩,g.1.2⟩
    · exact interval_jump_finite f 0 h pos x e


open scoped Classical in
/-- Scalar real additivity on nonnegative lengths, using rational
density. This applies to finite intensities only after discarding top. -/
theorem linear_nonnegative (F : ℝ → ℝ) (F0 : F 0 = 0)
    (add : ∀ h j, 0 ≤ h → 0 ≤ j → F (h + j) = F h + F j) (nn : ∀ h, 0 ≤ h → 0 ≤ F h)
    (h : ℝ) (h0 : 0 ≤ h) : F h=h*F 1 := by
  have mono {a b : ℝ} (a0 : 0≤a) (ab : a≤b) : F a≤F b := by
    have r:=add a (b-a) a0 (sub_nonneg.mpr ab)
    rw [show a+(b-a)=b by ring] at r
    linarith [nn _ (sub_nonneg.mpr ab)]
  have N (n : ℕ) (w : ℝ) (w0 : 0≤w) : F ((n:ℝ)*w)=(n:ℝ)*F w := by
    induction n with
    | zero => simp [F0]
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add _ _ (mul_nonneg
        (Nat.cast_nonneg _) w0) w0,ih,add_mul,one_mul]
  have Q (q : ℚ) (q0 : 0≤(q:ℝ)) : F q=(q:ℝ)*F 1 := by
    have D : (q.den:ℝ)≠0 := by exact_mod_cast q.den_nz
    have Q0 : (0:ℚ)≤q := by exact_mod_cast q0
    have p : 0≤q.num := Rat.num_nonneg.mpr Q0
    have Z : (q.den:ℝ)*(q:ℝ)=((q.num.toNat):ℝ) := by
      rw [Rat.cast_def,show ((q.num.toNat):ℝ)=(q.num:ℝ) by exact_mod_cast Int.toNat_of_nonneg p]
      field_simp
    have E := (N q.den q q0).symm.trans
      (congrArg F Z |>.trans
        ((by simpa using N q.num.toNat 1 (by norm_num)) :
          F q.num.toNat = (q.num.toNat : ℝ) * F 1))
    apply mul_left_cancel₀ D
    calc
      (q.den:ℝ)*F q = (q.num.toNat:ℝ)*F 1 := E
      _ = (q.den:ℝ)*((q:ℝ)*F 1) := by rw [←mul_assoc,Z]
  have f1 := nn 1 (by norm_num)
  rcases f1.eq_or_lt with eq|p
  · have eq' : F 1=0:=eq.symm
    obtain ⟨q,hq,qt⟩:=exists_rat_btwn (show h<h+1 by linarith)
    have q0 := h0.trans hq.le
    have hle := mono h0 hq.le
    rw [Q q q0,eq',mul_zero] at hle
    simpa [eq'] using le_antisymm hle (nn h h0)
  · apply le_antisymm
    · by_contra! bad
      obtain ⟨q,hq,qt⟩:=exists_rat_btwn ((lt_div_iff₀ p).mpr bad)
      have hle := mono h0 hq.le
      rw [Q q (h0.trans hq.le)] at hle
      exact (not_lt_of_ge hle) ((lt_div_iff₀ p).mp qt)
    · by_contra! bad
      obtain ⟨q,hq,qt⟩:=exists_rat_btwn ((div_lt_iff₀ p).mpr bad)
      have q0 := (div_nonneg (nn h h0) p.le).trans hq.le
      have hle := mono q0 qt.le
      rw [Q q q0] at hle
      exact (not_lt_of_ge hle) ((div_lt_iff₀ p).mp hq)

open scoped Classical in
include law in
theorem marked_interval_exact (x e : X) {B : Set (RayPair X)} (mB : MeasurableSet B)
    (a h : ℝ) (h0 : 0 ≤ h) :
    (∫⁻ f,markCount x e B a h f ∂P)=ENNReal.ofReal h*twoIntensity C P law x e B := by
  let I (h : ℝ):=∫⁻ f,markCount x e B 0 h f ∂P
  let F (h : ℝ):=(I h).toReal
  have finite (h : ℝ) (h0 : 0≤h) : I h≠⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (markCount_expected_le C P law x e B h h0)
  have Iadd (h j : ℝ) (h0 : 0≤h) (j0 : 0≤j) : I (h+j)=I h+I j := by
    change (∫⁻ f,markCount x e B 0 (h+j) f ∂P)=_
    simp_rw [markCount_split x e B 0 h j h0 j0,zero_add]
    rw [lintegral_add_left' (markCount_ae C P law x e mB 0 h)]
    have sh := markCount_expected_shift C P law x e mB h 0 j
    simpa [I,zero_add] using congrArg (fun t=>I h+t) (by simpa only [add_zero] using sh)
  have f0 : F 0=0 := by
    have q : I 0 = 0 :=
      le_antisymm (by simpa using markCount_expected_le C P law x e B 0 le_rfl) bot_le
    simp [F,q]
  have Fadd (h j : ℝ) (h0 : 0≤h) (j0 : 0≤j) : F (h+j)=F h+F j := by
    simp only [F,Iadd h j h0 j0,ENNReal.toReal_add (finite h h0) (finite j j0)]
  have one : I 1=twoIntensity C P law x e B := by
    rw [twoIntensity_apply C P law x e mB]
    apply lintegral_congr_ae
    filter_upwards [raw_no_deterministic_jump C P (pairLaw_of_raw C P law) x e 1] with f hf
    unfold markCount
    congr 2
    ext t
    constructor
    · rintro ⟨⟨⟨lo,hi⟩,j⟩,b⟩
      have ne : t≠1 := fun eq=>hf (eq ▸ j)
      exact ⟨⟨⟨lo,lt_of_le_of_ne (by simpa using hi) ne⟩,j⟩,b⟩
    · rintro ⟨⟨⟨lo,hi⟩,j⟩,m⟩
      exact ⟨⟨⟨lo,by simpa using hi.le⟩,j⟩,m⟩
  have scale := linear_nonnegative F f0 Fadd (fun _ _=>ENNReal.toReal_nonneg) h h0
  calc
    _=I h := by simpa only [add_zero] using markCount_expected_shift C P law x e mB a 0 h
    _=ENNReal.ofReal (F h) := (ENNReal.ofReal_toReal (finite h h0)).symm
    _=ENNReal.ofReal h*twoIntensity C P law x e B := by
      rw [scale,ENNReal.ofReal_mul h0,show ENNReal.ofReal (F 1)=I 1 from ENNReal.ofReal_toReal
        (finite 1 (by norm_num)),one]


open scoped Classical in
/-- Count qualifying marked jumps for this edge only if its observed labels go from false to
true. -/
def edgeBinCount (d : X → Bool) (k : ℕ) (u v z T H l r L : ℝ) (closed : Bool)
    (f : RegularPath X) (p : X × X) : ℝ≥0∞ :=
  if d p.1=false ∧ d p.2=true then
    markCount p.1 p.2 (palmBin d p.2 k u v z T H l r closed) L u f else 0

open scoped Classical in
/-- Two-sided intensity of the center-bin ray event on a false-to-true edge, zero on all other
edges. -/
def edgeBinIntensity (d : X → Bool) (k : ℕ) (u v z T H l r : ℝ) (closed : Bool)
    (p : X × X) : ℝ≥0∞ :=
  if d p.1=false ∧ d p.2=true then
    twoIntensity C P law p.1 p.2 (palmBin d p.2 k u v z T H l r closed) else 0

open scoped Classical in
include law in
theorem edgeBinCount_ae (d : X → Bool) (k : ℕ) (u v z T H l r L : ℝ) (closed : Bool)
    (hv : 0 ≤ v) (hz : 0 ≤ z) (p : X × X) :
    AEMeasurable (fun f=>edgeBinCount d k u v z T H l r L closed f p) P := by
  by_cases ok : d p.1=false ∧ d p.2=true
  · simpa only [edgeBinCount,ite_eq_left ok] using
      markCount_ae C P law p.1 p.2 (palmBin_meas d p.2 k u v z T H l r closed hv hz) L u
  · simp only [edgeBinCount,ite_eq_right ok]
    exact measurable_const.aemeasurable

open scoped Classical in
include law in
theorem edgeBinCount_mean (d : X → Bool) (k : ℕ) (u v z T H l r L : ℝ) (closed : Bool)
    (hv : 0 ≤ v) (hz : 0 ≤ z) (hu : 0 ≤ u) (p : X × X) :
    (∫⁻ f,edgeBinCount d k u v z T H l r L closed f p ∂P)=
    ENNReal.ofReal u*edgeBinIntensity C P law d k u v z T H l r closed p := by
  by_cases ok : d p.1=false ∧ d p.2=true
  · simpa only [edgeBinCount,edgeBinIntensity,ite_eq_left ok] using
      marked_interval_exact C P law p.1 p.2 (palmBin_meas d p.2 k u v z T H l r closed hv hz) L u hu
  · simp [edgeBinCount,edgeBinIntensity,ok]

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- The count of all the actual selected directed entrances equals
the Bernoulli indicator, not an estimate or an unbounded statistic. -/
theorem count_equals_bernoulli (d : X → Bool) (k : ℕ) (u v z T H l r L : ℝ) (closed : Bool)
    (f : RegularPath X) :
    (∑ p : X×X,edgeBinCount d k u v z T H l r L closed f p) =
      if ∃ a,markedCenter d k u v z T H l r closed f L a then 1 else 0 := by
  classical
  by_cases found : ∃ a,markedCenter d k u v z T H l r closed f L a
  · obtain ⟨t,tin,x,e,dx,de,jump,mark⟩:=found
    let p : X×X := (x,e)
    have found : ∃ a,markedCenter d k u v z T H l r closed f L a :=
      ⟨t,tin,x,e,dx,de,jump,mark⟩
    rw [ite_eq_left found]
    have chosen (q : X×X) (ok : d q.1=false ∧ d q.2=true) (s : ℝ)
        (mem : s∈markSites q.1 q.2 (palmBin d q.2 k u v z T H l r closed) L u f) :
        s=t ∧ q=p := by
      have de' : d (f.val t)=true := jump.2.1 ▸ de
      have dq' : d (f.val s)=true := mem.1.2.2.1 ▸ ok.2
      have st := guarded_movie_center_unique d f k u v z T L closed
        mem.1.1 tin dq' de' mem.2.1 mark.1
      have eq := jump_labels_unique (st ▸ mem.1.2) jump
      exact ⟨st,Prod.ext eq.1 eq.2⟩
    rw [Finset.sum_eq_single p]
    · have ok : d p.1=false ∧ d p.2=true := ⟨dx,de⟩
      have singleton : markSites p.1 p.2 (palmBin d p.2 k u v z T H l r closed) L u f={t} := by
        ext s
        exact ⟨fun mem=>Set.mem_singleton_iff.mpr (chosen p ok s mem).1,
          fun eq=>Set.mem_singleton_iff.mp eq ▸ (show t∈markSites p.1 p.2
            (palmBin d p.2 k u v z T H l r closed) L u f from ⟨⟨tin,jump⟩,mark⟩)⟩
      simp only [edgeBinCount,ite_eq_left ok,markCount,singleton,ncard_singleton,Nat.cast_one]
    · intro q _ ne
      by_cases ok : d q.1=false ∧ d q.2=true
      · have empty : markSites q.1 q.2 (palmBin d q.2 k u v z T H l r closed) L u f=∅ := by
          ext s
          exact ⟨fun mem=>(ne (chosen q ok s mem).2).elim,fun m=>m.elim⟩
        simp [edgeBinCount,ok,markCount,empty]
      · simp [edgeBinCount,ok]
    · simp
  · rw [ite_eq_right found]
    apply Finset.sum_eq_zero
    intro p _
    by_cases ok : d p.1=false ∧ d p.2=true
    · have empty : markSites p.1 p.2 (palmBin d p.2 k u v z T H l r closed) L u f=∅ := by
        ext s
        exact ⟨fun m=>(found ⟨s,m.1.1,p.1,p.2,ok.1,ok.2,m.1.2,m.2⟩).elim,fun m=>m.elim⟩
      simp [edgeBinCount,ok,markCount,empty]
    · simp [edgeBinCount,ok]

open scoped Classical in
include law in
/-- Exact Eq. (13) for the genuine raw competitor: the ordinary
restricted Boolean movie probability is width times stationary
concrete-bin marked intensity, summing all directed entering edges. -/
theorem ordinary_bin_probability (d : X → Bool) (k : ℕ) (u v z T H l r W L : ℝ) (closed : Bool)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) (hT : 0 ≤ T) (LT : T ≤ L) (hH : 0 ≤ H)
    (guard : L + u < W) (centralRoom : L + u + H ≤ W) (flankRoom : L + u + r + T ≤ W) :
    (P.map (readWindow d 0 W ∘ Subtype.val)) (OrdinaryBin W L k u v z T H l r closed) =
      ENNReal.ofReal u*(∑ p : X×X,edgeBinIntensity C P law d k u v z T H l r closed p) := by
  let E := (readWindow d 0 W ∘ (Subtype.val : RegularPath X→ℝ→X)) ⁻¹'
    (OrdinaryBin W L k u v z T H l r closed)
  have mB := ordinaryBin_meas W L k u v z T H l r closed hv hz
  have mR : Measurable (readWindow d 0 W ∘ (Subtype.val : RegularPath X→ℝ→X)) :=
    (readWindow_meas d 0 W).comp measurable_subtypeVal
  have mE : MeasurableSet E := mB.preimage mR
  have point (f : RegularPath X) : E.indicator (fun _=>(1:ℝ≥0∞)) f=
      ∑ p : X×X,edgeBinCount d k u v z T H l r L closed f p := by
    have iff' : f∈E ↔ ∃ a,markedCenter d k u v z T H l r closed f L a :=
      ordinary_actual_bin d k u v z T H l r W L closed hT LT hH guard centralRoom flankRoom f
    rw [count_equals_bernoulli,Set.indicator_apply,iff']
  rw [Measure.map_apply mR mB]
  calc
    P E = ∫⁻ f,E.indicator (fun _=>(1:ℝ≥0∞)) f ∂P := by rw [lintegral_indicator_const mE,one_mul]
    _ = ∫⁻ f,(∑ p : X×X,edgeBinCount d k u v z T H l r L closed f p) ∂P :=
      lintegral_congr point
    _ = ∑ p : X×X,∫⁻ f,edgeBinCount d k u v z T H l r L closed f p ∂P := by
      rw [lintegral_finsetSum' _ (fun p _=>edgeBinCount_ae C P law d k u v z T H l r L closed hv hz
        p)]
    _ = _ := by
      simp_rw [edgeBinCount_mean C P law d k u v z T H l r L closed hv hz hu]
      rw [Finset.mul_sum]

open scoped Classical in
include law in
theorem ordinary_short_window_pair (d : X → Bool) (k : ℕ) (u v z b w s : ℝ) (closed : Bool)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) (hL : 0 < reach k v z)
    (hb : 0 ≤ b) (hs : 0 < s) (width : s ≤ w / 2) :
    let L:=reach k v z
    let W':=2*L+u+b+w-w/2
    let H:=b+w/2+L
    let Q:=P.map (readWindow d 0 W' ∘ Subtype.val)
    Q (OrdinaryBin W' L k u v z L H (b-s) b closed) =
      ENNReal.ofReal u*(∑ p : X×X,edgeBinIntensity C P law d k u v z L H (b-s) b closed p) ∧
    Q (OrdinaryBin W' L k u v z L H b (b+s) closed) =
      ENNReal.ofReal u*(∑ p : X×X,edgeBinIntensity C P law d k u v z L H b (b+s) closed p) := by
  intro L W' H Q
  change 0<L at hL
  have g : L+u<W' := by dsimp [W'];linarith
  have ch : L+u+H≤W' := by dsimp [H,W'];linarith
  have H0 : 0≤H := by dsimp [H];linarith
  constructor
  · exact ordinary_bin_probability C P law d k u v z L H (b - s) b W' L closed
      hu hv hz hL.le le_rfl H0 g ch (by dsimp [W']; linarith)
  · exact ordinary_bin_probability C P law d k u v z L H b (b + s) W' L closed
      hu hv hz hL.le le_rfl H0 g ch (by dsimp [W']; linarith)


open scoped Classical in
theorem seek_recap {R T a : ℝ} (m : Film) (b : Bool)
    (readR : seek R a m b < R) (readT : seek R a m b < T) :
    seek T a m b=seek R a m b := by
  let s:=seek R a m b
  apply le_antisymm
  · apply le_of_forall_gt
    intro y sy
    let bound:=min y (min R T)
    have bgt : s<bound := lt_min sy (lt_min readR readT)
    have w : ∃ q : ℚ,probe R a m b q<bound := by
      by_contra! no
      exact (not_le_of_gt bgt) (le_ciInf no)
    obtain ⟨q,hq⟩:=w
    have ok : 0≤(q:ℝ) ∧ (q:ℝ)<R ∧ a<(q:ℝ) ∧ m q=b := by
      by_contra failed
      rw [probe,ite_eq_right failed] at hq
      have below : bound≤R := (min_le_right ..).trans (min_le_left ..)
      exact (not_lt_of_ge below) hq
    rw [probe,ite_eq_left ok] at hq
    have qT : (q:ℝ)<T := hq.trans_le ((min_le_right ..).trans (min_le_right ..))
    have e : probe T a m b q=(q:ℝ) := ite_eq_left ⟨ok.1,qT,ok.2.2⟩
    exact ((ciInf_le (probe_bdd ..) q).trans_eq e).trans_lt (hq.trans_le (min_le_left ..))
  · apply le_ciInf
    intro q
    unfold probe
    split
    · rename_i hit
      by_cases enough : (q:ℝ)<R
      · have z : probe R a m b q=(q:ℝ) := ite_eq_left ⟨hit.1,enough,hit.2.2⟩
        exact (ciInf_le (probe_bdd ..) q).trans_eq z
      · exact readR.le.trans (not_lt.mp enough)
    · exact readT.le

open scoped Classical in
theorem budget_nn (l : List Band) (h : ∀ q ∈ l, 0 ≤ q.1) : 0≤budget l := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih =>
    exact add_nonneg (h p List.mem_cons_self) (ih (fun q hq=>h q (List.mem_cons_of_mem _ hq)))

open scoped Classical in
theorem strict_budget_recap (m : Film) (l : List Band)
    (nn : ∀ q ∈ l, 0 ≤ q.1) (strict : ∀ q ∈ l, ∀ y ∈ q.2, y < q.1) (b : Bool) (a R T : ℝ)
    (roomR : a + budget l ≤ R) (roomT : a + budget l ≤ T) :
    hits R m a b l ↔ hits T m a b l := by
  induction l generalizing a R T b with
  | nil => rfl
  | cons p l ih =>
    have tail_nn (q) (hq : q∈l) : 0≤q.1 := nn q (List.mem_cons_of_mem _ hq)
    have tail_strict (q) (hq : q∈l) (y) (hy : y∈q.2) : y<q.1 :=
      strict q (List.mem_cons_of_mem _ hq) y hy
    have forward {R T : ℝ} (roomR : a+budget (p::l)≤R) (roomT : a+budget (p::l)≤T)
        (in' : hits R m a b (p::l)) :
        hits T m a b (p::l) := by
      let s:=seek R a m (!b)
      change s<R ∧ s-a∈p.2 ∧ s-a≤p.1 ∧ hits R m s (!b) l at in'
      have slt : s-a<p.1 := strict p List.mem_cons_self _ in'.2.1
      have bn := budget_nn l tail_nn
      change a+(p.1+budget l)≤R at roomR
      change a+(p.1+budget l)≤T at roomT
      have sT : s<T := by linarith
      change seek T a m (!b)<T ∧ _ ∧ _ ∧ _
      rw [seek_recap m (!b) in'.1 sT]
      exact ⟨sT,in'.2.1,in'.2.2.1,
        (ih tail_nn tail_strict (!b) s R T (by linarith) (by linarith)).mp in'.2.2.2⟩
    exact ⟨forward roomR roomT,forward roomT roomR⟩

open scoped Classical in
theorem exterior_budget (u v z : ℝ) (closed : Bool) (k : ℕ) :
    budget (exteriorWord u v z closed k)=reach k v z := by
  induction k with
  | zero => simp [budget,exteriorWord,reach]
  | succ k ih =>
    change v+(z+budget (exteriorWord u v z closed k))=reach (k+1) v z
    rw [ih]
    simp only [reach,Nat.cast_succ]
    ring

open scoped Classical in
theorem exterior_open_upper (u v z : ℝ) (k : ℕ) :
    ∀ q∈exteriorWord u v z false k,∀ s∈q.2,s<q.1 := by
  induction k with
  | zero =>
    intro q hq
    have e:=List.mem_singleton.mp hq
    rw [e]
    exact fun _ h=>h.2
  | succ k ih =>
    intro q hq
    simp only [exteriorWord,List.mem_cons,Bool.false_eq_true,ite_false] at hq
    rcases hq with rfl|rfl|h
    · exact fun _ h=>h.2
    · exact fun _ h=>h.2
    · exact ih _ h

open scoped Classical in
/-- The paper's open flank test is cap insensitive once the full
sum of its upper bounds fits, including a cap at exactly L. -/
theorem exact_open_flank_budget (u v z : ℝ) (k : ℕ)
    (hv : 0 ≤ v) (hz : 0 ≤ z) (m : Film) (T : ℝ) (room : reach k v z ≤ T) :
    hits (reach k v z) m 0 false (exteriorWord u v z false k) ↔
      hits T m 0 false (exteriorWord u v z false k) := by
  apply strict_budget_recap m _
    (fun q h=>(exteriorWord_valid u hv hz false k q h).1)
    (exterior_open_upper u v z k)
  · simp [exterior_budget]
  · simpa [exterior_budget] using room

end C195.MovieBin
