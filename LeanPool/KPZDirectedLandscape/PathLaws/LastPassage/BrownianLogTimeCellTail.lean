/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianLogTimeCellEvent
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBulkContinuity
public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.DyadicCellTail

/-! Continuity for the Brownian log-time cell, Brownian tail route Step 6. -/

@[expose] public section

open scoped NNReal

namespace PathLaws.DL

/-- The normalized Brownian bulk value is pathwise continuous on a log-time cell
(Brownian tail route Step 6, `P:cross-prob`). -/
theorem continuous_brownian_log_time_cell (n : ℕ+) (u : ℝ)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) :
    Continuous (fun s : ℝ => (n.val : ℝ) ^ ((1 : ℝ) / 6) *
      (Real.exp (-(u + (n.val : ℝ) ^ (-(1 : ℝ) / 3) * s) / 2) *
        shortExitBulkValue n 0 (Real.toNNReal
          (Real.exp (u + (n.val : ℝ) ^ (-(1 : ℝ) / 3) * s))) zero_le g -
            2 * Real.sqrt (n.val : ℝ))) := by
  -- Compose endpoint continuity with the affine log-time change.
  have ht : Continuous (fun s : ℝ => u + (n.val : ℝ) ^ (-(1 : ℝ) / 3) * s) :=
    continuous_const.add (continuous_const.mul continuous_id)
  exact continuous_const.mul (((Real.continuous_exp.comp ((ht.neg).div_const 2)).mul
    ((continuous_shortExitBulkValue_log n g).comp ht)).sub continuous_const)


/-- The dyadic cell estimate extends to every pair of cell points by continuity
(Brownian tail route Step 6, `P:cross-prob`). -/
theorem dyadic_cell_continuous_pair_bound {Ω : Type*} (F : ℝ → Ω → ℝ)
    (m : ℝ) (hm : 0 ≤ m) (ω : Ω) (hc : Continuous (fun s => F s ω))
    (hω : ω ∉ ⋃ (k : ℕ) (j : Fin (2 ^ k)),
      {ω | m * ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ k <
        |F (((j.val + 1 : ℕ) : ℝ) / 2 ^ k) ω - F ((j.val : ℝ) / 2 ^ k) ω|})
    (s t : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |F s ω - F t ω| ≤ (2 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 4))) * m := by
  -- Approximate each point by the dyadic floor, including at 1.
  let d : ℝ → ℕ → ℝ := fun x k => (⌊x * (2 : ℝ) ^ k⌋₊ : ℝ) / 2 ^ k
  have hd (x : ℝ) (hx : 0 ≤ x) : Filter.Tendsto (d x) Filter.atTop (nhds x) := by
    exact (tendsto_nat_floor_mul_div_atTop hx).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hfloor (x : ℝ) (hx : x ≤ 1) (k : ℕ) : ⌊x * (2 : ℝ) ^ k⌋₊ ≤ 2 ^ k := by
    apply Nat.floor_le_of_le
    push_cast
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) k]
  have hbound (k : ℕ) : |F (d s k) ω - F (d t k) ω| ≤
      (2 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 4))) * m := by
    exact PathLaws.dyadic_points_le_of_not_mem F m hm ω hω k _ k _
      (hfloor s hs.2 k) (hfloor t ht.2 k)
  -- Pass the dyadic bound to the limit.
  have hlim : Filter.Tendsto (fun k => |F (d s k) ω - F (d t k) ω|)
      Filter.atTop (nhds |F s ω - F t ω|) :=
    ((hc.continuousAt.tendsto.comp (hd s hs.1)).sub
      (hc.continuousAt.tendsto.comp (hd t ht.1))).abs
  exact le_of_tendsto hlim (Filter.Eventually.of_forall hbound)


/-- A strict continuous cell oscillation is witnessed by a countable pair of dyadic
points (Brownian tail route Step 6, `P:cross-prob`). -/
theorem continuous_cell_event_eq_dyadic {Ω : Type*} (F : ℝ → Ω → ℝ) (r : ℝ)
    (hc : ∀ ω, Continuous (fun s => F s ω)) :
    {ω | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      r < |F s ω - F t ω|} =
    ⋃ (k : ℕ) (j : Fin (2 ^ k + 1)) (i : Fin (2 ^ k + 1)),
      {ω | r < |F ((j.val : ℝ) / 2 ^ k) ω - F ((i.val : ℝ) / 2 ^ k) ω|} := by
  classical
  ext ω
  constructor
  · rintro ⟨s, hs, t, ht, hst⟩
    -- Approximate both witnesses by dyadic floors at the same levels.
    let d : ℝ → ℕ → ℝ := fun x k => (⌊x * (2 : ℝ) ^ k⌋₊ : ℝ) / 2 ^ k
    have hd (x : ℝ) (hx : 0 ≤ x) : Filter.Tendsto (d x) Filter.atTop (nhds x) := by
      exact (tendsto_nat_floor_mul_div_atTop hx).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    have hfloor (x : ℝ) (hx : x ≤ 1) (k : ℕ) : ⌊x * (2 : ℝ) ^ k⌋₊ < 2 ^ k + 1 := by
      have hle : ⌊x * (2 : ℝ) ^ k⌋₊ ≤ 2 ^ k := by
        apply Nat.floor_le_of_le
        push_cast
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) k]
      omega
    have hlim : Filter.Tendsto (fun k => |F (d s k) ω - F (d t k) ω|)
        Filter.atTop (nhds |F s ω - F t ω|) :=
      (((hc ω).continuousAt.tendsto.comp (hd s hs.1)).sub
        ((hc ω).continuousAt.tendsto.comp (hd t ht.1))).abs
    obtain ⟨k, hk⟩ := (hlim.eventually (eventually_gt_nhds hst)).exists
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨⟨_, hfloor s hs.2 k⟩,
      Set.mem_iUnion.mpr ⟨⟨_, hfloor t ht.2 k⟩, hk⟩⟩⟩
  · intro h
    obtain ⟨k, j, i, hji⟩ := Set.mem_iUnion.mp h |>.imp fun _ h => Set.mem_iUnion.mp h |>.imp fun _
      h => Set.mem_iUnion.mp h
    have hmem (j : Fin (2 ^ k + 1)) : (j.val : ℝ) / 2 ^ k ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · apply (div_le_one (by positivity : (0 : ℝ) < 2 ^ k)).2
        exact_mod_cast (show j.val ≤ 2 ^ k by omega)
    exact ⟨_, hmem j, _, hmem i, hji⟩


/-- The continuum log-time cell oscillation is measurable and has a uniform
three-halves tail (Brownian tail route Step 6, `P:cross-prob`). -/
theorem brownian_log_time_cell_tail :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧
      ∀ (n : ℕ+) (P : MeasureTheory.Measure (StationaryOCY.LastPassageModel n.val))
        [MeasureTheory.IsProbabilityMeasure P],
        (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
        ProbabilityTheory.iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val
          i) P →
        ∀ (u m : ℝ), 0 ≤ m →
        let N : ℝ := n.val
        let δ := N ^ (-(1 : ℝ) / 3)
        let F := fun s (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) => N ^ ((1 : ℝ) / 6) *
          (Real.exp (-(u + δ * s) / 2) *
            shortExitBulkValue n 0 (Real.toNNReal (Real.exp (u + δ * s))) zero_le g -
              2 * Real.sqrt N)
        MeasurableSet {g | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
          (2 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 4))) * m < |F s g - F t g|} ∧
        (rectangleBrownianInputLaw n P).real {g |
          ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
            (2 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 4))) * m < |F s g - F t g|} ≤
          A * Real.exp (-b * m ^ ((3 : ℝ) / 2)) := by
  classical
  obtain ⟨A, b, hA, hb, htail⟩ := brownian_log_time_dyadic_cell_event_tail
  refine ⟨A, b, hA, hb, ?_⟩
  intro n P _ hB hind u m hm
  dsimp only
  let N : ℝ := n.val
  let δ : ℝ := N ^ (-(1 : ℝ) / 3)
  let F := fun s (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) => N ^ ((1 : ℝ) / 6) *
    (Real.exp (-(u + δ * s) / 2) *
      shortExitBulkValue n 0 (Real.toNNReal (Real.exp (u + δ * s))) zero_le g -
        2 * Real.sqrt N)
  let : MeasureTheory.IsProbabilityMeasure (rectangleBrownianInputLaw n P) :=
    isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  have hc (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) : Continuous (fun s => F s g) :=
    continuous_brownian_log_time_cell n u g
  have hmeas (s : ℝ) : Measurable (F s) := by
    exact (((measurable_shortExitBulkValue n 0 (Real.toNNReal (Real.exp (u + δ * s)))
      zero_le).const_mul (Real.exp (-(u + δ * s) / 2))).sub_const _).const_mul _
  constructor
  · -- Represent the strict event by a countable dyadic union.
    rw [continuous_cell_event_eq_dyadic F _ hc]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((hmeas _).sub (hmeas _)))
  · -- The continuum event is contained in the exceptional dyadic event.
    have hsub : {g | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        (2 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 4))) * m < |F s g - F t g|} ⊆
        ⋃ (k : ℕ) (j : Fin (2 ^ k)),
          {g | m * ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ k <
            |F (((j.val + 1 : ℕ) : ℝ) / 2 ^ k) g - F ((j.val : ℝ) / 2 ^ k) g|} := by
      intro g ⟨s, hs, t, ht, hst⟩
      by_contra hg
      exact (not_lt_of_ge (dyadic_cell_continuous_pair_bound F m hm g (hc g) hg s t hs ht)) hst
    exact (MeasureTheory.measureReal_mono hsub).trans (htail n P hB hind u m hm).2

end PathLaws.DL
end
