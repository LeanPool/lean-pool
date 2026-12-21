/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Tight

/-! Finite continuity covers for probability measures on Polish metric spaces. -/

@[expose] public section

open MeasureTheory Set
open scoped Topology ENNReal

namespace PathLaws

/-- A finite measure on a complete separable metric space has a finite cover by small
balls with null frontiers, outside a set of arbitrarily small measure. This combines
`MeasureTheory.isTightMeasureSet_singleton` and
`MeasureTheory.exists_null_frontier_thickening`. -/
theorem exists_finite_null_frontier_ball_cover
    {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ (s : Finset X) (r : X → ℝ),
      (∀ x ∈ s, 0 < r x ∧ r x < ε / 2 ∧ μ (frontier (Metric.ball x (r x))) = 0) ∧
      μ (⋃ x ∈ s, Metric.ball x (r x))ᶜ ≤ η := by
  classical
  -- Tightness supplies the high-mass compact set.
  obtain ⟨K, hK, hmass⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := μ))) η hη
  -- At each center choose a small ball whose frontier has zero mass.
  have hex : ∀ x : X, ∃ r ∈ Ioo (0 : ℝ) (ε / 2),
      μ (frontier (Metric.ball x r)) = 0 := by
    intro x
    simpa only [Metric.thickening_singleton] using
      (exists_null_frontier_thickening μ ({x} : Set X) (half_pos hε))
  choose r hr using hex
  -- Compactness reduces the open cover to finitely many of these balls.
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x => Metric.ball x (r x))
    (fun _ => Metric.isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr x).1.1⟩)
  refine ⟨s, r, ?_, ?_⟩
  · intro x hx
    exact ⟨(hr x).1.1, (hr x).1.2, (hr x).2⟩
  · exact (measure_mono (compl_subset_compl.mpr hs)).trans (hmass μ (by simp))

end PathLaws

namespace PathLaws

private theorem finite_tests_null_frontier {X I : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) (s : Finset I) (A : I → Set X)
    (h : ∀ i ∈ s, μ (frontier (A i)) = 0) :
    μ (frontier (⋂ i ∈ s, A i)) = 0 := by
  classical
  -- Finite intersections preserve null frontiers, one test at a time.
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha' := h a (Finset.mem_insert_self a s)
    have hs' := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.set_biInter_insert]
    exact
      (null_frontier_inter ha' hs')

/-- A finite Boolean membership profile for the null-frontier balls of
`exists_finite_null_frontier_ball_cover` gives measurable continuity fibers of small
diameter, with a small exceptional fiber, and their masses converge by
`ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'`. -/
theorem exists_finite_continuity_labeling
    {X ι : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ : ProbabilityMeasure X}
    {μs : ι → ProbabilityMeasure X} {L : Filter ι}
    (hμs : Filter.Tendsto μs L (𝓝 μ))
    {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ (n : ℕ) (f : X → (Fin n → Bool)) (bad : Fin n → Bool),
      Measurable f ∧
      (μ : Measure X) (f ⁻¹' {bad}) ≤ η ∧
      (∀ a, a ≠ bad → ∀ x y, f x = a → f y = a → dist x y < ε) ∧
      (∀ a, (μ : Measure X) (frontier (f ⁻¹' {a})) = 0) ∧
      (∀ a, Filter.Tendsto (fun i => (μs i : Measure X) (f ⁻¹' {a})) L
        (𝓝 ((μ : Measure X) (f ⁻¹' {a})))) := by
  classical
  -- Tightness gives finitely many small continuity balls.
  obtain ⟨s, r, hr, hmass⟩ := exists_finite_null_frontier_ball_cover (μ : Measure X) hε hη
  let e : Fin s.card ≃ s := (s.equivFin).symm
  let B : Fin s.card → Set X := fun i => Metric.ball (e i).val (r (e i).val)
  let f : X → (Fin s.card → Bool) := fun x i => decide (x ∈ B i)
  let bad : Fin s.card → Bool := fun _ => false
  have hB : ∀ i, (μ : Measure X) (frontier (B i)) = 0 :=
    fun i => (hr (e i).val (e i).property).2.2
  -- Each fiber is a finite intersection of ball and complement tests.
  let A : (Fin s.card → Bool) → Fin s.card → Set X :=
    fun a i => if a i then B i else (B i)ᶜ
  have hfiber : ∀ a, f ⁻¹' {a} = ⋂ i, A a i := by
    intro a
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iInter, A, f]
    constructor
    · intro h i
      have hi := congrFun h i
      cases hbi : a i <;> simp_all
    · intro h
      funext i
      have hi := h i
      cases hbi : a i <;> simp_all
  have hfront : ∀ a, (μ : Measure X) (frontier (f ⁻¹' {a})) = 0 := by
    intro a
    rw [hfiber a]
    have h := finite_tests_null_frontier (μ : Measure X) Finset.univ (A a) (by
      intro i _
      dsimp [A]
      split <;> simp only [frontier_compl, hB])
    simpa only [Finset.mem_univ, iInter_true] using h
  refine ⟨s.card, f, bad, ?_, ?_, ?_, hfront, ?_⟩
  · -- Coordinate tests are measurable.
    apply Measurable.of_eval
    intro i
    change Measurable (fun x => decide (x ∈ B i))
    have hm : Measurable (fun x : X => if x ∈ B i then true else false) :=
      Measurable.ite (Metric.isOpen_ball.measurableSet : MeasurableSet (B i))
        measurable_const measurable_const
    convert hm using 1
    funext x
    by_cases h : x ∈ B i <;> simp [h]
  · -- The all-false fiber lies outside the covering balls.
    apply (measure_mono ?_).trans hmass
    intro x hx
    simp only [mem_preimage, mem_singleton_iff] at hx
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    intro z hz hxz
    let i := e.symm ⟨z, hz⟩
    have hi : x ∉ B i := of_decide_eq_false (congrFun hx i)
    exact hi (by simpa [B, i] using hxz)
  · -- A nonzero profile selects one ball common to both points.
    intro a ha x y hx hy
    have hex : ∃ i, a i = true := by
      by_contra h
      apply ha
      funext i
      have hi : a i ≠ true := fun hh => h ⟨i, hh⟩
      cases hbi : a i <;> simp_all [bad]
    obtain ⟨i, hi⟩ := hex
    have hx' : x ∈ B i := by
      have := congrFun hx i
      simpa [f, hi] using this
    have hy' : y ∈ B i := by
      have := congrFun hy i
      simpa [f, hi] using this
    have hx'' : dist x (e i).val < r (e i).val := hx'
    have hy'' : dist y (e i).val < r (e i).val := hy'
    have hr' := (hr (e i).val (e i).property).2.1
    have ht := dist_triangle x (e i).val y
    rw [dist_comm (e i).val y] at ht
    linarith
  · -- Portmanteau applies to every continuity fiber.
    intro a
    exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμs (hfront a)

end PathLaws
