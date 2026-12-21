/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-! # Finite lower rectangles

Identification and continuity-set inputs for finite-dimensional weak limits.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace PathLaws

/-- Finite lower rectangles determine a probability law, by `borel_eq_generateFrom_Iic`
 and `ext_of_generate_finite`. -/
theorem measure_eq_of_lower_rectangles {k : ℕ}
    (μ ν : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ a : Fin k → ℝ, μ (pi univ (fun i => Iic (a i))) =
      ν (pi univ (fun i => Iic (a i)))) : μ = ν := by
  classical
  -- Coordinate lower rays generate the product Borel σ-algebra.
  let C : Fin k → Set (Set ℝ) := fun _ => range Iic
  have hgen : (inferInstance : MeasurableSpace (Fin k → ℝ)) =
      MeasurableSpace.generateFrom (pi univ '' pi univ C) := by
    apply (generateFrom_eq_pi (C := C) ?_ ?_).symm
    · intro i
      exact (borel_eq_generateFrom_Iic ℝ).symm.trans BorelSpace.measurable_eq.symm
    · intro i
      exact ⟨fun n : ℕ => Iic (n : ℝ), fun n => ⟨(n : ℝ), rfl⟩, by
        ext x
        simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
        exact exists_nat_ge x⟩
  -- Intersections of lower rays are lower rays, so the rectangles form a π-system.
  have hpi : IsPiSystem (pi univ '' pi univ C) := by
    apply IsPiSystem.pi
    rintro i _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact ⟨min a b, (Iic_inter_Iic).symm⟩
  apply ext_of_generate_finite (pi univ '' pi univ C) hgen hpi _
    (by simp only [measure_univ])
  rintro _ ⟨U, hU, rfl⟩
  choose a ha using fun i => hU i (mem_univ i)
  have hUeq : U = fun i => Iic (a i) := funext (fun i => (ha i).symm)
  rw [hUeq]
  exact h a

/-- At a corner with null coordinate hyperplanes, Portmanteau gives convergence
of lower rectangle probabilities (`ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'`). -/
theorem tendsto_lower_rectangle_of_tendsto {k : ℕ} {ι : Type*} {L : Filter ι}
    {μ : ProbabilityMeasure (Fin k → ℝ)} {μs : ι → ProbabilityMeasure (Fin k → ℝ)}
    (hlim : Tendsto μs L (𝓝 μ)) (a : Fin k → ℝ)
    (hatom : ∀ i, (μ : Measure (Fin k → ℝ)) {x | x i = a i} = 0) :
    Tendsto (fun j => (μs j : Measure (Fin k → ℝ)) (pi univ (fun i => Iic (a i)))) L
      (𝓝 ((μ : Measure (Fin k → ℝ)) (pi univ (fun i => Iic (a i))))) := by
  -- The frontier lies in the union of coordinate hyperplanes.
  have hclosed : IsClosed (pi univ (fun i => Iic (a i))) := by
    exact isClosed_set_pi (fun i _ => isClosed_Iic)
  have hfront : frontier (pi univ (fun i => Iic (a i))) ⊆
      ⋃ i, {x : Fin k → ℝ | x i = a i} := by
    intro x hx
    have hxle : ∀ i, x i ≤ a i := by
      have := (frontier_subset_closure hx)
      rw [hclosed.closure_eq] at this
      simpa only [Set.mem_pi, mem_univ, true_implies, mem_Iic] using this
    by_contra hn
    have hxlt : ∀ i, x i < a i := by
      intro i
      have hne : x i ≠ a i := by
        intro heq
        exact hn (mem_iUnion.mpr ⟨i, heq⟩)
      exact lt_of_le_of_ne (hxle i) hne
    have hopen : IsOpen (⋂ i, {x : Fin k → ℝ | x i < a i}) :=
      isOpen_iInter_of_finite (fun i => isOpen_Iio.preimage (continuous_apply i))
    have hsub : (⋂ i, {x : Fin k → ℝ | x i < a i}) ⊆
        pi univ (fun i => Iic (a i)) := by
      intro y hy i _
      exact le_of_lt (mem_iInter.mp hy i)
    have hint : x ∈ interior (pi univ (fun i => Iic (a i))) :=
      mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hopen.mem_nhds (mem_iInter.mpr hxlt))
        hsub)
    exact (hclosed.frontier_eq ▸ hx).2 hint
  -- A finite union of null hyperplanes is null; apply the continuity-set theorem.
  have hnull : (μ : Measure (Fin k → ℝ)) (frontier (pi univ (fun i => Iic (a i)))) = 0 :=
    measure_mono_null hfront (measure_iUnion_null hatom)
  exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim hnull

/-- Each coordinate has at most countably many atoms, by
`Measure.countable_meas_level_set_pos`. -/
theorem countable_coordinate_atoms {k : ℕ} (μ : ProbabilityMeasure (Fin k → ℝ))
    (i : Fin k) :
    {a : ℝ | (μ : Measure (Fin k → ℝ)) {x | x i = a} ≠ 0}.Countable := by
  simpa only [pos_iff_ne_zero] using
    (Measure.countable_meas_level_set_pos (μ := (μ : Measure (Fin k → ℝ)))
      (continuous_apply i).measurable)

/-- A prescribed rectangle limit agrees with a weak limit at every corner with
null coordinate hyperplanes, by `tendsto_lower_rectangle_of_tendsto`. -/
theorem lower_rectangle_limit_eq_of_tendsto {k : ℕ} {ι : Type*} {L : Filter ι}
    [NeBot L] {μ : ProbabilityMeasure (Fin k → ℝ)}
    {μs : ι → ProbabilityMeasure (Fin k → ℝ)}
    (hlim : Tendsto μs L (𝓝 μ)) (a : Fin k → ℝ)
    (hatom : ∀ i, (μ : Measure (Fin k → ℝ)) {x | x i = a i} = 0)
    {p : ENNReal}
    (hp : Tendsto (fun j => (μs j : Measure (Fin k → ℝ))
      (pi univ (fun i => Iic (a i)))) L (𝓝 p)) :
    p = (μ : Measure (Fin k → ℝ)) (pi univ (fun i => Iic (a i))) := by
  -- Both limits describe the same rectangle probability sequence.
  exact tendsto_nhds_unique hp (tendsto_lower_rectangle_of_tendsto hlim a hatom)

/-- Laws agreeing at all common coordinate continuity corners are equal, by
`Antitone.measure_iInter` and `measure_eq_of_lower_rectangles`. -/
theorem probabilityMeasure_eq_of_common_continuity_rectangles {k : ℕ}
    (μ ν : ProbabilityMeasure (Fin k → ℝ))
    (h : ∀ a : Fin k → ℝ,
      (∀ i, (μ : Measure (Fin k → ℝ)) {x | x i = a i} = 0) →
      (∀ i, (ν : Measure (Fin k → ℝ)) {x | x i = a i} = 0) →
      (μ : Measure (Fin k → ℝ)) (pi univ (fun i => Iic (a i))) =
      (ν : Measure (Fin k → ℝ)) (pi univ (fun i => Iic (a i)))) : μ = ν := by
  classical
  let : IsProbabilityMeasure (μ : Measure (Fin k → ℝ)) := μ.property
  let : IsProbabilityMeasure (ν : Measure (Fin k → ℝ)) := ν.property
  apply Subtype.ext
  apply measure_eq_of_lower_rectangles (μ : Measure (Fin k → ℝ)) (ν : Measure (Fin k → ℝ))
  intro c
  -- Select atom-free points in shrinking intervals above each coordinate.
  have hex (n : ℕ) (i : Fin k) : ∃ x : ℝ,
      c i < x ∧ x < c i + 1 / ((n : ℝ) + 1) ∧
      (μ : Measure (Fin k → ℝ)) {y | y i = x} = 0 ∧
      (ν : Measure (Fin k → ℝ)) {y | y i = x} = 0 := by
    let A := {x : ℝ | (μ : Measure (Fin k → ℝ)) {y | y i = x} ≠ 0} ∪
      {x : ℝ | (ν : Measure (Fin k → ℝ)) {y | y i = x} ≠ 0}
    have hd : Dense Aᶜ := (Set.Countable.dense_compl ℝ ((countable_coordinate_atoms μ i).union
      (countable_coordinate_atoms ν i)))
    have hi : (Ioo (c i) (c i + 1 / ((n : ℝ) + 1))).Nonempty :=
      nonempty_Ioo.mpr (lt_add_of_pos_right _ (by positivity))
    obtain ⟨x, hx, hxA⟩ := hd.inter_open_nonempty _ isOpen_Ioo hi
    exact ⟨x, hx.1, hx.2, by simpa [A] using hxA⟩
  choose b hb using hex
  let d : ℕ → Fin k → ℝ := fun n i => Nat.rec (b 0 i) (fun m z => min z (b (m+1) i)) n
  have hdstep (n : ℕ) (i : Fin k) : d (n+1) i = min (d n i) (b (n+1) i) := rfl
  have hdle (n : ℕ) (i : Fin k) : d n i ≤ b n i := by
    cases n with
    | zero => exact le_rfl
    | succ n => rw [hdstep]; exact min_le_right _ _
  have hdprops (n : ℕ) (i : Fin k) : c i < d n i ∧
      (μ : Measure (Fin k → ℝ)) {y | y i = d n i} = 0 ∧
      (ν : Measure (Fin k → ℝ)) {y | y i = d n i} = 0 := by
    induction n with
    | zero => exact ⟨(hb 0 i).1, (hb 0 i).2.2⟩
    | succ n ih =>
      rw [hdstep]
      rcases le_total (d n i) (b (n+1) i) with hl | hl
      · rw [min_eq_left hl]; exact ih
      · rw [min_eq_right hl]; exact ⟨(hb (n+1) i).1, (hb (n+1) i).2.2⟩
  let S : ℕ → Set (Fin k → ℝ) := fun n => pi univ (fun i => Iic (d n i))
  have hanti : Antitone S := by
    apply antitone_nat_of_succ_le
    intro n x hx i hi
    exact (hx i hi).trans (by rw [hdstep]; exact min_le_left _ _)
  have hmeas (n : ℕ) : MeasurableSet (S n) := by
    exact MeasurableSet.univ_pi (fun i => measurableSet_Iic)
  have hinter : (⋂ n, S n) = pi univ (fun i => Iic (c i)) := by
    ext x
    constructor
    · intro hx i _
      by_contra hn
      have hpos : 0 < x i - c i := sub_pos.mpr (lt_of_not_ge hn)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      have hx' := (mem_iInter.mp hx n) i (mem_univ i)
      change x i ≤ d n i at hx'
      have hb' := (hb n i).2.1
      have hd' := hdle n i
      linarith
    · intro hx
      apply mem_iInter.mpr
      intro n i hi
      exact (hx i hi).trans (hdprops n i).1.le
  -- Continuity from above extends the equalities to the original corner.
  have heq (n : ℕ) : (μ : Measure (Fin k → ℝ)) (S n) = (ν : Measure (Fin k → ℝ)) (S n) :=
    h (d n) (fun i => (hdprops n i).2.1) (fun i => (hdprops n i).2.2)
  rw [← hinter, hanti.measure_iInter (fun n => (hmeas n).nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩, hanti.measure_iInter (fun n => (hmeas n).nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩]
  exact iInf_congr heq

/-- Tight laws with convergent lower rectangle probabilities have a unique weak
limit. This is the general weak-limit identification helper for Corwin–Hammond
Proposition 3.12 (H2): tightness and the actual rectangle limits are inputs,
and Prokhorov compactness together with `lower_rectangle_limit_eq_of_tendsto`
discharges the omitted identification step at coordinate continuity corners. -/
theorem exists_tendsto_probabilityMeasure_of_lower_rectangles {k : ℕ}
    (Q : ℕ → ProbabilityMeasure (Fin k → ℝ)) (p : (Fin k → ℝ) → ENNReal)
    (htight : IsTightMeasureSet (range (fun n => (Q n).toMeasure)))
    (hp : ∀ a, Tendsto (fun n => (Q n : Measure (Fin k → ℝ))
      (pi univ (fun i => Iic (a i)))) atTop (𝓝 (p a))) :
    ∃ P : ProbabilityMeasure (Fin k → ℝ), Tendsto Q atTop (𝓝 P) ∧
      ∀ a, (∀ i, (P : Measure (Fin k → ℝ)) {x | x i = a i} = 0) →
        p a = (P : Measure (Fin k → ℝ)) (pi univ (fun i => Iic (a i))) := by
  classical
  -- Prokhorov supplies a compact closure and an accumulation law.
  have hcompact : IsCompact (closure (range Q)) := by
    apply isCompact_closure_of_isTightMeasureSet
    change IsTightMeasureSet (ProbabilityMeasure.toMeasure '' range Q)
    rw [← Set.range_comp]
    exact htight
  have hmem : ∀ᶠ n in atTop, Q n ∈ closure (range Q) :=
    Eventually.of_forall (fun n => subset_closure (mem_range_self n))
  obtain ⟨P, _, hP⟩ := hcompact.exists_mapClusterPt (f := atTop) (u := Q) (by simpa using hmem)
  -- Each accumulation law is compatible with the prescribed rectangle limits.
  have hcompat (R : ProbabilityMeasure (Fin k → ℝ)) (hR : MapClusterPt R atTop Q)
      (a : Fin k → ℝ)
      (ha : ∀ i, (R : Measure (Fin k → ℝ)) {x | x i = a i} = 0) :
      p a = (R : Measure (Fin k → ℝ)) (pi univ (fun i => Iic (a i))) := by
    obtain ⟨φ, hφ, hφR⟩ := hR.tendsto_subseq
    exact lower_rectangle_limit_eq_of_tendsto hφR a ha ((hp a).comp hφ.tendsto_atTop)
  have hunique (R : ProbabilityMeasure (Fin k → ℝ)) (hR : MapClusterPt R atTop Q) : R = P := by
    apply probabilityMeasure_eq_of_common_continuity_rectangles
    intro a hRatom hPatom
    exact (hcompat R hR a hRatom).symm.trans (hcompat P hP a hPatom)
  -- Compactness and uniqueness force the entire sequence to converge.
  have hlim : Tendsto Q atTop (𝓝 P) :=
    hcompact.tendsto_nhds_of_unique_mapClusterPt hmem (fun R _ hR => hunique R hR)
  exact ⟨P, hlim, fun a ha => lower_rectangle_limit_eq_of_tendsto hlim a ha (hp a)⟩

end PathLaws
