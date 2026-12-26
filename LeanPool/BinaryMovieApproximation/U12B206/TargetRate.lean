/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B206.DyadicCounts
public import LeanPool.BinaryMovieApproximation.U12B206.GridPalm
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! On the fixed original stationary target the *observable* crossing
rate converges, under exactly integrability of the true count. This
does not require a uniform activity bound on approximating rivals. -/

@[expose] public section
namespace U12B206
open Set Filter MeasureTheory A62U12.Ideal A62U12.Path U12B172 U12B176
open scoped Topology ENNReal
noncomputable section



open scoped Classical in
/-- Every real time shift preserves the law of the Boolean film. -/
def lineStationary (P : Measure Film) := ∀ a : ℝ,MeasurePreserving (timeShift a) P P

open scoped Classical in
/-- Sample a film at all integer multiples of a fixed time step. -/
def sample (h : ℝ) (f : Film) : GridWord := fun j=>f.val ((j:ℝ)*h)
open scoped Classical in
theorem sample_measurable (h : ℝ) : Measurable (sample h) :=
  Measurable.of_eval fun j=>(measurable_pi_apply ((j:ℝ)*h)).comp measurable_subtypeVal

open scoped Classical in
theorem grid_stationary_of_line (P : Measure Film) (st : lineStationary P) (h : ℝ) :
    stationaryGrid (P.map (sample h)) := by
  intro z
  have comm : translate z ∘ sample h=sample h ∘ timeShift ((z:ℝ)*h) := by
    funext f j
    change f.val ((↑(j+z):ℝ)*h)=f.val ((j:ℝ)*h+(z:ℝ)*h)
    push_cast
    rw [add_mul]
  have mp : Measurable (translate z) := Measurable.of_eval fun j=>measurable_pi_apply (j+z)
  refine ⟨mp,?_⟩
  rw [Measure.map_map mp (sample_measurable h),comm,
    ←Measure.map_map (sample_measurable h) (st _).measurable,(st _).map_eq]

open scoped Classical in
/-- Number of dyadic cells showing a false-to-true endpoint change. -/
def gridCount (n : ℕ) (f : Film) : ℝ := (gridUp f n).card
open scoped Classical in
/-- Number of actual false-to-true jumps in the interval `(0, 1]`. -/
def trueCount (f : Film) : ℝ := (upJumps f 0 1).ncard

open scoped Classical in
/-- Films whose values at the specified dyadic cell endpoints change from false to true. -/
def cellEvent (n : ℕ) (i : Fin (2 ^ n)) : Set Film :=
  {f | f.val (beginning n i.val)=false ∧ f.val (ending n i.val)=true}

open scoped Classical in
theorem cell_measurable (n : ℕ) (i : Fin (2 ^ n)) : MeasurableSet (cellEvent n i) := by
  have h (t : ℝ) (b : Bool) : MeasurableSet {f : Film | f.val t=b} :=
    measurableSet_eq_fun ((measurable_pi_apply t).comp measurable_subtypeVal) measurable_const
  exact (h _ _).inter (h _ _)

open scoped Classical in
theorem count_eq_sum (n : ℕ) (f : Film) :
    gridCount n f=∑ i : Fin (2^n),(cellEvent n i).indicator (fun _=> (1:ℝ)) f := by
  classical
  simp only [gridCount,gridUp,Finset.card_filter, Nat.cast_sum, Set.indicator_apply,
    cellEvent,Set.mem_ofPred_eq]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> norm_num

open scoped Classical in
theorem gridCount_measurable (n : ℕ) : Measurable (gridCount n) := by
  simp_rw [funext (count_eq_sum n)]
  exact Finset.measurable_sum _ fun i _=>measurable_const.indicator (cell_measurable n i)

open scoped Classical in
theorem trueCount_measurable : Measurable trueCount := by
  apply measurable_of_tendsto_metrizable gridCount_measurable
  apply tendsto_pi_nhds.mpr
  intro f
  apply Tendsto.congr' _ (tendsto_const_nhds (x:=trueCount f))
  exact (dyadic_count_eventually_exact f).mono (fun n hn=>by simp [gridCount,trueCount,hn])

open scoped Classical in
theorem cellRate (P : Measure Film) (st : lineStationary P) (n : ℕ) (i : Fin (2 ^ n)) :
    P.real (cellEvent n i)=(P.map (sample (mesh n))).real ingress := by
  have eq : cellEvent n i=(timeShift (ending n i.val)) ⁻¹' (sample (mesh n) ⁻¹' ingress) := by
    ext f
    change (f.val (beginning n i.val)=false ∧ f.val (ending n i.val)=true) ↔
      (f.val (((↑(-1:ℤ)):ℝ)*mesh n+ending n i.val)=false ∧ f.val
        (((↑(0:ℤ)):ℝ)*mesh n+ending n i.val)=true)
    norm_num only [Int.cast_neg,Int.cast_one,Int.cast_zero]
    rw [show (-1:ℝ)*mesh n+ending n i.val=beginning n
      i.val by unfold ending; ring,zero_mul,zero_add]
  unfold Measure.real
  rw [eq,(st _).measure_preimage ((ingress_measurable.preimage
    (sample_measurable _)).nullMeasurableSet),
    Measure.map_apply (sample_measurable _) ingress_measurable]

open scoped Classical in
theorem exact_dyadic_rate (P : Measure Film) [IsFiniteMeasure P] (st : lineStationary P)
    (n : ℕ) :
    ∫ f,gridCount n f ∂P=(P.map (sample (mesh n))).real ingress/mesh n := by
  simp_rw [count_eq_sum]
  rw [integral_finsetSum _ (fun i _=>(integrable_const _).indicator (cell_measurable n i))]
  simp_rw [integral_indicator_const (1:ℝ) (cell_measurable n _),cellRate P st,smul_eq_mul,mul_one]
  simp [mesh,div_eq_mul_inv, mul_comm]

open scoped Classical in
/-- The actual grid event seen by the color observation, with the
stationary target's exact finite mean crossing count as the limit. -/
theorem native_dyadic_intensity (P : Measure Film) [IsFiniteMeasure P] (st : lineStationary P)
    (fin : Integrable trueCount P) :
    Tendsto (fun n=>(P.map (sample (mesh n))).real ingress/mesh n)
      atTop (𝓝 (∫ f,trueCount f ∂P)) := by
  simp_rw [←exact_dyadic_rate P st]
  apply tendsto_integral_of_dominated_convergence trueCount
    (fun n=>(gridCount_measurable n).aestronglyMeasurable) fin
  · intro n
    exact Eventually.of_forall fun f=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      unfold gridCount trueCount
      exact_mod_cast upCount_dominated f n
  · exact Eventually.of_forall fun f=>Tendsto.congr'
      ((dyadic_count_eventually_exact f).mono (fun n hn=>by simp [gridCount,trueCount,hn]))
      tendsto_const_nhds

end
end U12B206
