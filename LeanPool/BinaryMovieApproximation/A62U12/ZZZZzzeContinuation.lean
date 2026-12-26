/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzbLastRow

/-! Supports the binary-movie formalization, beginning with `weight`. -/

@[expose] public section

noncomputable section

namespace A62U12.Ideal
open A62U12.Path A62U12.Bridge A62U12.Family A62U12.Window A62U12.Accuracy A62U12.Mark
  MeasureTheory Set
open scoped ENNReal NNReal
/-- Discrete register measurable structure for computing continuation values. -/
local instance spaceContinuation (k : ℕ) : MeasurableSpace (Reg k) := ⊤
local instance singlesContinuation (k : ℕ) : MeasurableSingletonClass (Reg k) := ⟨fun _ => trivial⟩
/-- Joint transition-and-duration weight of the next original register visit. -/
def weight (k c hc) := regDraw (nextK k) (idealVisit k (s2 k c hc))
/-- Expected value of a tape observable after appending one further register visit. -/
def nextValue (k c hc) (P : Tape (Reg k) → ℝ≥0∞) := row (clockBase (Reg k)) (weight k c hc)
    (advance Prod.fst) P
theorem mark_density_meas (k c hc) : Measurable (idealVisit k (s2 k c hc)) :=
  measurable_from_prod_countable_right (fun s => density_meas k c hc s)
theorem continuation_meas (k c hc) {P : Tape (Reg k) → ℝ≥0∞} (hP : Measurable P) :
    Measurable (nextValue k c hc P) :=
  row_meas _ (regDraw_meas _ _ (mark_density_meas ..)) (advance_meas _
    (measurable_of_countable _)) hP
theorem sum_marks (k c hc) (H : Marked (Reg k) → ℝ≥0∞) (hH : Measurable H) (p : Reg k → ℝ≥0∞) :
    (∫⁻ z, (p z.1 * idealVisit k (s2 k c hc) z)*H z ∂clockBase (Reg k))=
      ∑ s,p s*∫⁻ t,H (s,t) ∂holding k c hc s := by
  rw [lintegral_prod (fun z => (p z.1 * idealVisit k (s2 k c hc) z)*H z) ((((measurable_of_countable
    p).comp measurable_fst).mul (mark_density_meas k c hc)).mul hH).aemeasurable,
    lintegral_count,tsum_fintype]
  apply Finset.sum_congr rfl;intro s _
  rw [holding_density,lintegral_withDensity_eq_lintegral_mul _ (density_meas k c hc s)
    (show Measurable (fun t => H (s,t)) from hH.comp measurable_prodMk_left)]
  simp only [mul_assoc];
  exact lintegral_const_mul (p s) ((density_meas k c hc s).mul (hH.comp measurable_prodMk_left))
theorem next_disintegrated (k c hc) (P : Tape (Reg k) → ℝ≥0∞) (hP : Measurable P) (h : Tape
    (Reg k)) :
    nextValue k c hc P h=∑ y,nextK k h.2.1 (!h.2.1.1,y)*
      ∫⁻ t,P (advance Prod.fst (h,((!h.2.1.1,y),t))) ∂holding k c hc (!h.2.1.1,y) := by
  rw [show nextValue k c hc P h=∑ s,nextK k h.2.1 s*∫⁻ t,P (advance Prod.fst
    (h,(s,t))) ∂holding k c hc s from
    sum_marks k c hc (fun z => P (advance Prod.fst (h,z)))
      (hP.comp ((advance_meas _ (measurable_of_countable _)).comp measurable_prodMk_left)) (nextK k
        h.2.1)]
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  cases e : h.2.1.1 <;> simp [nextK,old,e]
theorem next_unit (k c hc) (h : Tape (Reg k)) : (∫⁻ z,weight k c hc (h,z) ∂clockBase
    (Reg k))=1 := by
  have u := sum_marks k c hc (fun _ => 1) measurable_const (nextK k h.2.1)
  simpa [weight,regDraw,draw,nextK,←ENNReal.ofReal_sum_of_nonneg
    (fun i _ => old_nonneg _ h.2.1 i),(old_doubly _).1] using u
/-- Indicator that clipping the tape to width `W` produces a movie in `E`. -/
def gate {k} (W : ℝ) (E : Set (Icc 0 W → Bool)) (h : Tape (Reg k)) : ℝ≥0∞ :=
  (clip W ⁻¹' E).indicator 1 h
/-- Window-event continuation under a bounded number of future register draws. -/
def trunc (k c hc) (W : ℝ) (E : Set (Icc 0 W → Bool)) :=
  Window.value (clockBase (Reg k)) (weight k c hc) (advance Prod.fst) Prod.fst W (gate W E)
theorem trunc_meas (k c hc) (W : ℝ) {E : Set (Icc 0 W → Bool)} (hE : MeasurableSet E) (n : ℕ) :
    Measurable (trunc k c hc W E n) := value_meas _ _ (regDraw_meas _ _ (mark_density_meas ..))
    (advance_meas _ (measurable_of_countable _)) measurable_fst (measurable_const.indicator
      ((clip_meas _) hE)) n
theorem late_value (k c hc W E n) (h : Tape (Reg k)) (late : W < h.1) :
    trunc k c hc W E n h=gate W E h := by
  cases n <;> simp [trunc,Window.value,not_le.mpr late]
theorem through_cap (k c hc W E n) (h : Tape (Reg k)) :
    trunc k c hc W E (n+1) h=nextValue k c hc (trunc k c hc W E n) h := by
  by_cases early : h.1≤W
  · simp [trunc,Window.value,early,nextValue]
  · have late := lt_of_not_ge early
    have remains (z : Marked (Reg k)) : W<(advance Prod.fst (h,z)).1 :=
      lt_of_lt_of_le late (le_add_of_nonneg_right z.2.val_nonneg)
    have eq (z : Marked (Reg k)) : clip W (advance Prod.fst (h,z))=clip W h := by
      funext t;exact ite_eq_right (not_le.mpr (t.property.2.trans_lt late))
    have same (z : Marked (Reg k)) : trunc k c hc W E n (advance Prod.fst (h,z))=gate W E h := by
      rw [late_value _ _ _ _ _ _ _ (remains z)]
      classical
      by_cases e : clip W h∈E <;> simp [gate,Set.indicator,eq z,e]
    rw [late_value _ _ _ _ _ _ _ late,nextValue,row]
    simp only [same];
    rw [lintegral_mul_const' _ _ (by by_cases e : clip W h∈E <;> simp [gate,e]),next_unit,one_mul]
end A62U12.Ideal
