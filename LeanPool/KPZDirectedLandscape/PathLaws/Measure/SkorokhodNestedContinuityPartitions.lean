/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.ProbabilityContinuityPartition
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Skorokhod nested continuity partitions -/

@[expose] public section
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace PathLaws

private lemma frontier_iInter_subset_of_finite
    {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]
    (A : ι → Set X) :
    frontier (⋂ i, A i) ⊆ ⋃ i, frontier (A i) := by
  -- Outside every individual frontier, closure membership implies interior membership.
  intro x hx
  by_contra hxU
  have hxnot : ∀ i, x ∉ frontier (A i) := by
    intro i hxi
    exact hxU (mem_iUnion.2 ⟨i, hxi⟩)
  have hxcl : ∀ i, x ∈ closure (A i) := by
    intro i
    exact closure_mono (iInter_subset A i) hx.1
  have hxint : ∀ i, x ∈ interior (A i) := by
    intro i
    by_contra hxi
    exact hxnot i ⟨hxcl i, hxi⟩
  have hxmem : x ∈ ⋂ i, interior (A i) :=
    mem_iInter.2 hxint
  have hsub : (⋂ i, interior (A i)) ⊆ ⋂ i, A i := by
    intro z hz
    exact mem_iInter.2 fun i => interior_subset (mem_iInter.1 hz i)
  have hopen : IsOpen (⋂ i, interior (A i)) :=
    isOpen_iInter_of_finite fun _ => isOpen_interior
  exact hx.2 (interior_maximal hsub hopen hxmem)

private lemma measure_frontier_iInter_eq_zero
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {ι : Type*} [Finite ι]
    (A : ι → Set X) (hA : ∀ i, μ (frontier (A i)) = 0) :
    μ (frontier (⋂ i, A i)) = 0 := by
  exact measure_mono_null
    (frontier_iInter_subset_of_finite A)
    (measure_iUnion_null hA)

/-- Nested continuity fibers with summably small exceptional fibers, constructed from
`exists_finite_continuity_labeling` and the Portmanteau theorem for DOV L:Sn-tight. -/
theorem exists_nested_continuity_labels
    {S : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] {P : ProbabilityMeasure S}
    {Q : ℕ → ProbabilityMeasure S} (hQ : Tendsto Q atTop (𝓝 P)) :
    ∃ d : ℕ → ℕ, ∃ f : (k : ℕ) → S → (Fin (d k) → Bool),
      (∀ k, Measurable (f k)) ∧
      (∀ m (a : (k : Fin (m+1)) → (Fin (d k.val) → Bool)),
        let E := {x : S | ∀ k : Fin (m+1), f k.val x = a k}
        (P : Measure S) (frontier E) = 0 ∧
          Tendsto (fun n => (Q n : Measure S) E) atTop (𝓝 ((P : Measure S) E))) ∧
      ∀ᵐ x ∂(P : Measure S), ∀ᶠ m : ℕ in atTop,
        ∀ y : S, (∀ k : Fin (m+1), f k.val y = f k.val x) →
          dist x y < (1 / 2 : ℝ)^m := by
  classical
  have hδ (k : ℕ) : 0 < (1 / 2 : ℝ) ^ k := by
    positivity
  -- Choose one labeling at each scale, simultaneously for the full sequence.
  choose d f b hf hbad hdiam hfront hconv using fun k : ℕ =>
    exists_finite_continuity_labeling hQ (hδ k)
      (show 0 < ENNReal.ofReal ((1 / 2 : ℝ) ^ k) from ENNReal.ofReal_pos.mpr (hδ k))
  refine ⟨d, f, hf, ?_, ?_⟩
  · -- A prefix fiber is a finite intersection of continuity fibers.
    intro m a
    dsimp only
    have hset :
        {x : S | ∀ k : Fin (m + 1), f k.val x = a k} =
          ⋂ k : Fin (m + 1), {x : S | f k.val x = a k} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter]
    have hE :
        (P : Measure S)
            (frontier {x : S | ∀ k : Fin (m + 1), f k.val x = a k}) = 0 := by
      rw [hset]
      exact measure_frontier_iInter_eq_zero
        (μ := (P : Measure S))
        (fun k : Fin (m + 1) => {x : S | f k.val x = a k})
        (fun k => hfront k.val (a k))
    -- Portmanteau gives convergence along the entire sequence.
    exact ⟨hE, ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hQ hE⟩
  · let bad : ℕ → Set S := fun k => (f k) ⁻¹' {b k}
    have hbad' (k : ℕ) :
        (P : Measure S) (bad k) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      exact hbad k
    -- The exceptional masses are bounded by a geometric series.
    have hsum : (∑' k : ℕ, (P : Measure S) (bad k)) ≠ ∞ := by
      have hle : (∑' k : ℕ, (P : Measure S) (bad k)) ≤ 2 := by
        calc
          _ ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) :=
            tsum_le_tsum hbad'
          _ = 2 := by
            simp_rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) := by
              rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
              norm_num
            rw [hhalf, ENNReal.tsum_geometric_two]
      exact (hle.trans_lt (by norm_num)).ne
    -- Borel–Cantelli excludes the exceptional fiber eventually.
    filter_upwards [MeasureTheory.ae_eventually_notMem hsum] with x hx
    filter_upwards [hx] with m hm
    intro y hy
    -- The last coordinate of a prefix controls the diameter.
    have hne : f m x ≠ b m := hm
    exact hdiam m (f m x) hne x y rfl (hy ⟨m, Nat.lt_succ_self m⟩)

end PathLaws
