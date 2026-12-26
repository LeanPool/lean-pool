/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzzcReversedLine

/-! Supports the binary-movie formalization, beginning with `region`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology ENNReal NNReal

/-- Boolean membership test for states carrying the specified observed color. -/
def region {X : Type*} (b : X → Bool) (y : Bool) (j : X):=decide (b j=y)
theorem in_region {X : Type*} (b : X → Bool) (y : Bool) (j : Inside (region b y)) :
    b j=y := of_decide_eq_true j.property
/-- A duration cap together with an allowed set of real durations. -/
abbrev Band := ℝ × Set ℝ
/-- Sum of the individual caps in the duration-band word. -/
def budget (ls : List Band) := (ls.map Prod.fst).sum
/-- Every band has a nonnegative cap and a measurable duration set. -/
def validWord (ls : List Band) := ∀ q∈ls,0≤q.1 ∧ MeasurableSet q.2
/-- Successive color changes occur before the horizon and satisfy their duration bands and caps. -/
def hits (T : ℝ) (m : Film) (a : ℝ) (y : Bool) : List Band→Prop
  | [] => True
  | q::l => let s:=seek T a m (!y)
            s<T ∧ s-a∈q.2 ∧ s-a≤q.1 ∧ hits T m s (!y) l
theorem hits_meas {Z : Type*} [MeasurableSpace Z] {m : Z → Film} {a : Z → ℝ} (mm : Measurable m)
    (ma :
    Measurable a)
    (T : ℝ) (y : Bool) (l : List Band) (vl : validWord l) : MeasurableSet {z | hits T (m z)
      (a z) y l} := by
  induction l generalizing y a with
  | nil => exact MeasurableSet.univ
  | cons q l ih =>
    have ms:=seek_meas T ma mm (!y)
    exact (measurableSet_lt ms measurable_const).inter (((vl q List.mem_cons_self).2.preimage
      (ms.sub ma)).inter
      ((measurableSet_le (ms.sub ma) measurable_const).inter (ih ms (!y) (fun i hi => vl i
        (List.mem_cons_of_mem _ hi)))))
theorem seek_floor (T a : ℝ) (at' : a ≤ T) (m : Film) (y : Bool) : a≤seek T a m y := by
  apply le_ciInf;intro q;unfold probe;split <;> grind
theorem seek_region {T a : ℝ} {m n : Film} (y : Bool) (eq : ∀ t, a < t → t < T → m t = n t) :
    seek T a m y=seek T a n y := by
  unfold seek;congr 1;funext q;by_cases h : a<(q:ℝ) <;> by_cases r : (q:ℝ)<T <;> simp [probe,h,r,eq]
theorem hits_local (T a : ℝ) (at' : a ≤ T) {m n : Film} (eq : ∀ t, a < t → t < T → m t = n t)
    (y : Bool) (l : List Band) : hits T m a y l ↔ hits T n a y l := by
  induction l generalizing a y with
  | nil => rfl
  | cons q l ih =>
    have se := seek_region (!y) eq
    simp only [hits, se]; by_cases h : seek T a n (!y) < T
    · rw [ih _ h.le (fun t ht hT => eq t ((seek_floor T a at' n (!y)).trans_lt ht) hT)]
    · simp [h]
/-- Extend the finite-window Boolean movie by false outside its domain. -/
def bandView (a T : ℝ) (m : Icc a T → Bool) (t : ℝ) := if h : t∈Icc a T then m ⟨t,h⟩ else false
theorem bandView_meas (a T : ℝ) : Measurable (bandView a T) := by
  apply Measurable.of_eval;
  intro t;
  unfold bandView;
  split <;> first | exact measurable_pi_apply _ | exact measurable_const
/-- Finite-window movies passing the full sequence of color-change and duration tests. -/
def bandEvent (a T : ℝ) (y : Bool) (ls : List Band) : Set (Icc a T→Bool) := {m | hits T
    (bandView a T m) a y ls}
theorem bandEvent_meas (a T : ℝ) (y : Bool) (ls : List Band) (vl : validWord ls) : MeasurableSet
    (bandEvent a T y ls) :=
  hits_meas (bandView_meas ..) measurable_const T y ls vl
theorem bandEvent_unclip (a T : ℝ) (at' : a ≤ T) (y : Bool) (ls : List Band) (m : Film) :
    ray (Icc a T) m∈bandEvent a T y ls ↔ hits T m a y ls := by
  apply hits_local _ _ at';intro t hh ht;simp [bandView,ray,hh.le,ht.le]
theorem seek_constant (a T : ℝ) (y : Bool) : seek T a (fun _ => y) (!y)=T := by
  cases y <;> simp [seek,probe]
variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem band_splice (b : X → Bool) (y : Bool) {a T s : ℝ} (ha : 0 ≤ a) (hs : s ∈ Ioo a T)
    (e : X) (out : b e = !y) (f : RegularPath X) (pin : f.val s = e) (q : Band) (ls : List Band) :
    ray (Icc a T) (spliceRead b y s f)∈bandEvent a T y (q::ls) ↔
    s-a∈q.2 ∧ s-a≤q.1 ∧ hits T (observeReg b f) s (!y) ls := by
  obtain ⟨r,sr,agr⟩:=(f.property s).1
  have se:=seek_step (m:=spliceRead b y s f) (b:=!y) (ha.trans (hs.1.trans hs.2).le) ha hs.1 sr
    (fun t _ ts => by cases y <;> simp [spliceRead,ts])
    (fun t st tr => by simp [spliceRead,st.not_gt,agr t st.le tr,pin,out])
  rw [min_eq_right (hs.1.trans hs.2).le,min_eq_right hs.2.le] at se
  rw [bandEvent_unclip _ _ (hs.1.trans hs.2).le,hits,se]
  simp only [hs.2,true_and]
  rw [hits_local T s hs.2.le (m:=spliceRead b y s f) (n:=observeReg b f)
    (fun t st _ => by simp [spliceRead,st.not_gt,observeReg])]

end A62U12.Ideal
