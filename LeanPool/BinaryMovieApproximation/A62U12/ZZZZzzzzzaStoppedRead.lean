/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzzActualRay

/-! Supports the binary-movie formalization, beginning with `flagged`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology ENNReal NNReal

variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
/-- Hide states of the selected color behind the seed and record the other states with a true
flag. -/
def flagged (d : X → Bool) (seed j : X) : Bool×X := if d j then (false,seed) else (true,j)
/-- Extend a flagged finite movie by the false seed outside the observation window. -/
def wholeView (T : ℝ) (seed : X) (m : Icc 0 T → Bool × X) (t : ℝ) : Bool×X :=
  if h : t∈Icc 0 T then m ⟨t,h⟩ else (false,seed)
omit [Fintype X] [DecidableEq X] [MeasurableSingletonClass X] in
theorem wholeView_meas (T : ℝ) (seed : X) : Measurable (wholeView T seed) := by
  apply Measurable.of_eval;
  intro t;
  unfold wholeView;
  split <;> first | exact measurable_pi_apply _ | exact measurable_const
/-- First decoded true flag in the observation window, capped at the horizon. -/
def firstTick (T : ℝ) (seed : X) (m : Icc 0 T → Bool × X) := layer T (fun t =>
    (wholeView T seed m t).1) 1
omit [Fintype X] [DecidableEq X] [MeasurableSingletonClass X] in
theorem firstTick_meas (T : ℝ) (seed : X) : Measurable (firstTick T seed) :=
  (layer_meas T 1).comp (Measurable.of_eval fun t => measurable_fst.comp
    ((measurable_pi_apply t).comp (wholeView_meas ..)))
/-- Flagged movies exposing destination `e` at their first detected change in the specified time
set. -/
def caught (T : ℝ) (seed e : X) (E : Set ℝ) : Set (Icc 0 T→Bool×X) :=
  {m | firstTick T seed m<T ∧ firstTick T seed m∈E ∧ rightGerm (wholeView T seed m)
    (firstTick T seed m) (true,e)}
theorem germ_at_meas {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass B] [Finite B] {f : A → ℝ → B} (mf : Measurable f) {s : A → ℝ}
    (ms : Measurable s) (e : B) : MeasurableSet {p | rightGerm (f p) (s p) e} := by
  classical
  let := Fintype.ofFinite B
  simp only [rightGerm, ofPred_exists, ofPred_and, ofPred_forall]; apply MeasurableSet.iUnion;
  intro r
  apply (measurableSet_lt ms measurable_const).inter; apply MeasurableSet.iInter; intro q
  by_cases h : q < r
  · simp only [h, true_implies];
    rw [show {p | s p < (q : ℝ) → f p q = e} = {p | s p < (q : ℝ)}ᶜ ∪ {p | f p q = e} by
        ext p; simp [imp_iff_not_or]]
    exact
      (measurableSet_lt ms measurable_const).compl.union
        (measurableSet_eq_fun ((measurable_pi_apply (q : ℝ)).comp mf) measurable_const)
  · simp [h]
omit [DecidableEq X] in
omit [Fintype X] in
theorem caught_meas [Finite X] (T : ℝ) (seed e : X) {E : Set ℝ} (mE : MeasurableSet
    E) : MeasurableSet
    (caught T seed e E) := by
  classical
  let := Fintype.ofFinite X
  exact
    (measurableSet_lt (firstTick_meas ..) measurable_const).inter ((mE.preimage
        (firstTick_meas ..)).inter (germ_at_meas (wholeView_meas ..) (firstTick_meas ..) _))
theorem sought_one (T : ℝ) (f : Film) : layer T f 1=seek T 0 f true := by norm_num [layer,on,slot]
omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem uncaught (T : ℝ) (seed e : X) (E : Set ℝ) : (fun _ : Icc 0 T =>
    (false,seed))∉caught T seed e E := by
  have con (t : ℝ) : (wholeView T seed (fun _ =>
    (false,seed)) t).1=false := by unfold wholeView;split <;> rfl
  have eq : firstTick T seed (fun _ => (false,seed))=T := by
    unfold firstTick;rw [sought_one];unfold seek;simp [probe,con]
  intro h;have hh:=h.1;rw [eq] at hh;exact lt_irrefl _ hh
omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem caught_splice (d : X → Bool) (T s : ℝ) (hs : s ∈ Ioo 0 T) (seed j e : X)
    (dj : d j = false) (f : RegularPath X) (pin : f.val s = j) (E : Set ℝ) :
    ray (Icc 0 T) (spliceRead (flagged d seed) (false, seed) s f) ∈ caught T seed e E ↔
      s ∈ E ∧ j = e := by
  let m := ray (Icc 0 T) (spliceRead (flagged d seed) (false, seed) s f)
  obtain ⟨b, sb, agree⟩ := (f.property s).1
  let v := min T b; have sv : s < v := lt_min hs.2 sb
  have before (q : ℝ) (hq : 0 < q) (qs : q < s) : wholeView T seed m q = (false, seed) := by
    simp [wholeView, m, ray, spliceRead, qs, hq.le, (qs.trans hs.2).le]
  have after (q : ℝ) (sq : s < q) (qv : q < v) : wholeView T seed m q = (true, j) := by
    have qt : q < T := (lt_min_iff.mp qv).1
    simp [wholeView, m, ray, spliceRead, sq.not_gt, (hs.1.trans sq).le, qt.le, flagged,
      agree q sq.le (lt_min_iff.mp qv).2, pin, dj]
  have tick : firstTick T seed m = s := by
    unfold firstTick; rw [sought_one]
    have nr : 0 ≤ T := (hs.1.trans hs.2).le
    have h :=
      seek_step (m := fun q => (wholeView T seed m q).1) (b := true) nr le_rfl hs.1 sv
        (fun q h hh => by simp [before q h hh]) (fun q h hh => by simp [after q h hh])
    simpa [min_eq_right nr, min_eq_right hs.2.le] using h
  have rg : rightGerm (wholeView T seed m) s (true, j) := by
    obtain ⟨r, sr, rv⟩ := exists_rat_btwn sv;
    exact ⟨r, sr, fun q sq qr => after q sq ((by exact_mod_cast qr : (q : ℝ) < r).trans rv)⟩
  change (firstTick T seed m < T ∧ firstTick T seed m ∈ E ∧ _) ↔ _
  rw [tick]; simp only [hs.2, true_and]; apply and_congr_right; intro _
  constructor
  · intro h; exact congrArg Prod.snd (right_unique rg h)
  · rintro rfl; exact rg

end A62U12.Ideal
