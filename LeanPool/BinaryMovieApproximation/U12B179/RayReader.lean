/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B176.Ingress
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZziHiddenDynamics

/-! Measurable dynamic readout on the product-ray observation space.
The reader is specified by a countable right germ, not a raw
evaluation of an arbitrary product function at a random index. -/

@[expose] public section
namespace U12B179
open A62U12.Ideal A62U12.Path U12B172 U12B176 MeasureTheory Set
open scoped ENNReal
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
/-- Extend a finite window path by the supplied state outside the window. -/
def extendRay (T : ℝ) (x : X) (m : Icc 0 T → X) (t : ℝ) : X :=
  if h : t∈Icc 0 T then m ⟨t,h⟩ else x

open scoped Classical in
omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
theorem extendRay_meas (T : ℝ) (x : X) : Measurable (extendRay T x) := by
  apply Measurable.of_eval
  intro t
  unfold extendRay
  split <;> first | exact measurable_pi_apply _ | exact measurable_const

open scoped Classical in
/-- Recover the right-germ state at the given time, defaulting to `x` if no germ exists. -/
def germRead (T : ℝ) (x : X) (p : ℝ × (Icc 0 T → X)) : X :=
  if h : ∃ e, rightGerm (extendRay T x p.2) p.1 e then Classical.choose h else x

open scoped Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem germRead_correct {T s : ℝ} {x e : X} {m : Icc 0 T → X}
    (h : rightGerm (extendRay T x m) s e) : germRead T x (s,m)=e := by
  unfold germRead
  split
  · exact right_unique (Classical.choose_spec ‹∃ _,_›) h
  · exact (‹¬∃ _,_› ⟨e,h⟩).elim

open scoped Classical in
omit [DecidableEq X] in
theorem germRead_meas (T : ℝ) (x : X) : Measurable (germRead T x) := by
  apply measurable_to_countable'
  intro e
  let G (a : X) := {p : ℝ × (Icc 0 T→X) | rightGerm (extendRay T x p.2) p.1 a}
  have mG (a : X) : MeasurableSet (G a) := germ_at_meas ((extendRay_meas T x).comp
    measurable_snd) measurable_fst a
  have eq : germRead T x ⁻¹' {e}=G e ∪ (⋃ a,G a)ᶜ∩{p | x=e} := by
    ext p
    simp only [mem_preimage,mem_singleton_iff,mem_union,mem_inter_iff,mem_compl_iff,
        mem_iUnion,mem_ofPred_eq,G]
    change germRead T x p=e ↔
      rightGerm (extendRay T x p.2) p.1 e ∨ (¬∃ a,rightGerm (extendRay T x p.2) p.1 a) ∧ x=e
    by_cases h : ∃ a,rightGerm (extendRay T x p.2) p.1 a
    · obtain ⟨a,ha⟩:=h
      rw [show germRead T x p=a from germRead_correct ha]
      constructor
      · intro q;exact Or.inl (q ▸ ha)
      · rintro (q|⟨n,_⟩)
        · exact right_unique ha q
        · exact (n ⟨a,ha⟩).elim
    · simp [germRead,h,show ¬rightGerm (extendRay T x p.2) p.1 e from fun he=>h ⟨e,he⟩]
  exact eq ▸ (mG e).union ((MeasurableSet.iUnion mG).compl.inter
    (measurableSet_eq_fun measurable_const measurable_const))

open scoped Classical in
/-- Read a regular state path on the closed window from zero to the horizon. -/
def movie (T : ℝ) (f : RegularPath X) : Icc 0 T→X :=
  ray (Icc 0 T) (observeReg id f)

open scoped Classical in
/-- Read a window with a constant initial segment spliced before the cut time. -/
def spliceMovie (T : ℝ) (x : X) (s : ℝ) (f : RegularPath X) : Icc 0 T→X :=
  ray (Icc 0 T) (spliceRead id x s f)

open scoped Classical in
/-- Flag times the path differs from the specified initial microstate. -/
def flagRay (T : ℝ) (x : X) (m : Icc 0 T → X) (u : Icc 0 T) :=
  flagged (atMicro x) x (m u)

open scoped Classical in
omit [Fintype X] in
theorem flagRay_meas [Finite X] (T : ℝ) (x : X) : Measurable (flagRay T x) := by
  classical
  let := Fintype.ofFinite X
  exact
    Measurable.of_eval (fun u=>(measurable_of_countable (flagged (atMicro x) x)).comp
        (measurable_pi_apply u))

open scoped Classical in
omit [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem flag_splice (T : ℝ) (x : X) (s : ℝ) (f : RegularPath X) :
    flagRay T x (spliceMovie T x s f)=ray (Icc 0 T) (spliceRead (flagged (atMicro x) x)
      (false,x) s f) := by
  funext u
  by_cases h : u.val<s <;> simp [flagRay,spliceMovie,ray,spliceRead,h,flagged,atMicro]

open scoped Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem germRead_movie (T : ℝ) (x : X) (f : RegularPath X) {u : ℝ} (u0 : 0 ≤ u) (uT : u < T) :
    germRead T x (u,movie T f)=f.val u := by
  apply germRead_correct
  obtain ⟨b,ub,stay⟩:=(f.property u).1
  obtain ⟨r,ur,rb⟩:=exists_rat_btwn (lt_min uT ub)
  refine ⟨r,ur,fun q uq qr=>?_⟩
  have qT := (lt_min_iff.mp ((show (q:ℝ)<(r:ℝ) by exact_mod_cast qr).trans rb)).1
  have qb := (lt_min_iff.mp ((show (q:ℝ)<(r:ℝ) by exact_mod_cast qr).trans rb)).2
  simpa [extendRay,movie,ray,observeReg,u0.trans uq.le,qT.le] using stay q uq.le qb

open scoped Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem germRead_splice (T : ℝ) (x : X) (f : RegularPath X) {u s : ℝ} (u0 : 0 ≤ u)
    (su : s ≤ u) (uT : u < T) : germRead T x (u,spliceMovie T x s f)=f.val u := by
  apply germRead_correct
  obtain ⟨b,ub,stay⟩:=(f.property u).1
  obtain ⟨r,ur,rb⟩:=exists_rat_btwn (lt_min uT ub)
  refine ⟨r,ur,fun q uq qr=>?_⟩
  have qT := (lt_min_iff.mp ((show (q:ℝ)<(r:ℝ) by exact_mod_cast qr).trans rb)).1
  have qb := (lt_min_iff.mp ((show (q:ℝ)<(r:ℝ) by exact_mod_cast qr).trans rb)).2
  simpa [extendRay,spliceMovie,spliceRead,ray,u0.trans uq.le,qT.le,(su.trans
    uq.le).not_gt] using stay q uq.le qb

open scoped Classical in
/-- Read a length-`L` state window from the path shifted to time `s`. -/
def afterRay (L : ℝ) (s : ℝ) (f : RegularPath X) : Icc 0 L→X := movie L (timeShift s f)

open scoped Classical in
omit [DecidableEq X] in
omit [Fintype X] in
theorem afterRay_meas [Finite X] (L : ℝ) : Measurable (fun p : ℝ × RegularPath
    X=>afterRay L p.1 p.2) := by
  classical
  let := Fintype.ofFinite X
  exact
    ((ray_meas _).comp (observeReg_meas _)).comp shift_flow_meas

open scoped Classical in
/-- Read a future window after the specified time using right-germ reconstruction. -/
def readFuture (T L : ℝ) (x : X) (p : ℝ × (Icc 0 T → X)) (q : Icc 0 L) :=
  germRead T x (p.1+q.val,p.2)

open scoped Classical in
omit [DecidableEq X] in
theorem readFuture_meas (T L : ℝ) (x : X) : Measurable (readFuture T L x) :=
  Measurable.of_eval (fun q=>(germRead_meas T x).comp
    ((measurable_fst.add_const q.val).prodMk measurable_snd))

open scoped Classical in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem readFuture_movie (T L : ℝ) (x : X) (f : RegularPath X) {s : ℝ} (s0 : 0 ≤ s) (sT : s +
    L < T) :
    readFuture T L x (s,movie T f)=afterRay L s f := by
  classical
  funext q
  change germRead T x (s+q.val,movie T f)=f.val (q.val+s)
  rw [germRead_movie T x f (add_nonneg s0 q.property.1)
    ((add_le_add_right q.property.2 s).trans_lt sT),add_comm]

open scoped Classical in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem readFuture_splice (T L : ℝ) (x : X) (f : RegularPath X) {s : ℝ} (s0 : 0 ≤ s) (sT : s +
    L < T) :
    readFuture T L x (s,spliceMovie T x s f)=afterRay L s f := by
  classical
  funext q
  change germRead T x (s+q.val,spliceMovie T x s f)=f.val (q.val+s)
  rw [germRead_splice T x f (add_nonneg s0 q.property.1) (le_add_of_nonneg_right q.property.1)
    ((add_le_add_right q.property.2 s).trans_lt sT),add_comm]

end
end U12B179
