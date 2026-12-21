/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryOrderedRectangleReadout
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryUpperRankTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryOrderedGap
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryFiniteEvalGrid
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.CountableBoxJointTightness

/-! # Brownian airy ordered grid weak limit -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace PathLaws.DL

/-- Each coordinate of the actual ordered grid laws is tight. The proof uses
the accepted fixed-rank bounds `rescaledBrownianMelonLaw_rank_upper_tail` and
`rescaledBrownianMelonLaw_rank_lower_tail`, together with finite-prefix
tightness. This is part of the author-approved rank-tail and rectangle route
for the finite-grid consequence of Corwin–Hammond Proposition 3.12 (H2).
The proposition instead extracts ordered particles from a limiting
determinantal point process. DOV `T:airy-line` supplies the scaling convention
and underlying path-space target. -/
theorem ordered_grid_coordinate_tight {k r N : ℕ} (y : Fin k → ℝ) (rank : Fin k → Fin r → ℕ)
    (hN : ∀ i j, rank i j < N + 1) (a : Fin (k * r)) :
    IsTightMeasureSet (range fun m => ((orderedRectangleLaw y rank hN m).map
      (fun v => v a)).toMeasure) := by
  classical
  let M (m : ℕ) : ProbabilityMeasure ℝ := (orderedRectangleLaw y rank hN m).map (fun v => v a)
  -- Finite prefixes are tight by finite unions of tight singleton laws.
  have hpref (T : ℕ) : IsTightMeasureSet ((fun m => (M m).toMeasure) '' Iio T) := by
    induction T with
    | zero =>
      exact (isTightMeasureSet_singleton (μ := (M 0).toMeasure)).subset (by simp)
    | succ T ih =>
      refine (ih.union (isTightMeasureSet_singleton (μ := (M T).toMeasure))).subset ?_
      rintro _ ⟨m, hm, rfl⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hm) with h | rfl
      · exact Or.inl ⟨m, h, rfl⟩
      · exact Or.inr rfl
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  -- Split an arbitrary positive ENNReal budget into two real tail budgets.
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
    by_cases h : ε = ∞
    · exact ⟨1, zero_lt_one, h ▸ le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h, (ENNReal.ofReal_toReal h).le⟩
  -- Decode the actual clock and rank, then shift both tail estimates by N.
  let i := (finProdFinEquiv.symm a).1
  let j := (finProdFinEquiv.symm a).2
  obtain ⟨L, _, hlower⟩ := rescaledBrownianMelonLaw_rank_lower_tail (y i) (rank i j) (δ / 2) (by
    positivity)
  obtain ⟨U, hupper⟩ := rescaledBrownianMelonLaw_rank_upper_tail (y i) (rank i j) (δ / 2) (by
    positivity)
  have ht : ∀ᶠ m in atTop, (M m).toMeasure (Icc (-L) (U : ℝ))ᶜ ≤ ε := by
    have hl := (tendsto_add_atTop_nat N).eventually hlower
    have hu := (tendsto_add_atTop_nat N).eventually hupper
    filter_upwards [hl, hu] with m hl hu
    obtain ⟨_, hr₁, hl⟩ := hl
    obtain ⟨_, hr₂, hu⟩ := hu
    let μ : ProbabilityMeasure (Fin (m + N + 1) → C(ℝ, ℝ)) :=
      rescaledBrownianMelonLaw ⟨m + N + 1, Nat.zero_lt_succ _⟩
    let f := orderedRectangleReadout y rank hN m
    have hf : Measurable f := measurable_orderedRectangleReadout y rank hN m
    -- Pull the compact-interval complement back through both actual maps.
    have hmap : (M m).toMeasure (Icc (-L) (U : ℝ))ᶜ =
        μ.toMeasure {w | w ⟨rank i j, hr₁⟩ (y i) < -L ∨ (U : ℝ) < w ⟨rank i j, hr₁⟩ (y i)} := by
      change (((μ.map f).map (fun v => v a)).toMeasure) _ = _
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_pi_apply a)
        isClosed_Icc.isOpen_compl.measurableSet,
        ProbabilityMeasure.toMeasure_map, Measure.map_apply hf]
      · congr 1
        ext w
        change ¬ (-L ≤ w ⟨rank i j, hr₁⟩ (y i) ∧ w ⟨rank i j, hr₁⟩ (y i) ≤ (U : ℝ)) ↔ _
        simp only [mem_ofPred_eq, not_and_or, not_le]
      · exact (measurable_pi_apply a) isClosed_Icc.isOpen_compl.measurableSet
    -- The lower and upper events cover the complement and each uses half the budget.
    rw [hmap]
    calc
      μ.toMeasure {w | w ⟨rank i j, hr₁⟩ (y i) < -L ∨ (U : ℝ) < w ⟨rank i j, hr₁⟩ (y i)} ≤
          μ.toMeasure {w | w ⟨rank i j, hr₁⟩ (y i) ≤ -L} +
          μ.toMeasure {w | (U : ℝ) < w ⟨rank i j, hr₁⟩ (y i)} := by
        refine (measure_mono ?_).trans (measure_union_le _ _)
        intro w hw
        rcases hw with h | h
        · exact Or.inl h.le
        · exact Or.inr h
      _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := by
        apply add_le_add
        · rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hl.le
        · rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hu.le
      _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
      _ ≤ ε := hδε
  -- Unite the eventual interval with a compact set for every earlier law.
  obtain ⟨T, hT⟩ := eventually_atTop.mp ht
  obtain ⟨K, hK, hKM⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (hpref T) ε hε
  refine ⟨K ∪ Icc (-L) (U : ℝ), hK.union isCompact_Icc, ?_⟩
  rintro _ ⟨m, rfl⟩
  rcases lt_or_ge m T with hm | hm
  · exact (measure_mono (compl_subset_compl.mpr subset_union_left)).trans (hKM _ ⟨m, hm, rfl⟩)
  · exact (measure_mono (compl_subset_compl.mpr subset_union_right)).trans (hT m hm)

/-- Conditional identification for the actual DOV `T:airy-line` grid laws,
using the accepted `tendsto_orderedRectangleLaw_lower_rectangle` and
`exists_tendsto_probabilityMeasure_of_lower_rectangles`. Tightness is an input
to this auxiliary step of the author-approved rank-tail and rectangle route
for Corwin–Hammond Proposition 3.12 (H2). The proposition derives the finite
ordered law by extraction from a limiting determinantal point process; this
step identifies subsequential limits through lower-rectangle probabilities.
DOV `T:airy-line` gives the scaling convention and the underlying path-space
target. -/
theorem ordered_grid_limit_of_tight {k r N : ℕ}
    (y : Fin k → ℝ) (hy : StrictMono y) (rank : Fin k → Fin r → ℕ)
    (hN : ∀ i j, rank i j < N + 1)
    (ht : IsTightMeasureSet (range fun m => (orderedRectangleLaw y rank hN m).toMeasure)) :
    ∃ P : ProbabilityMeasure (Fin (k * r) → ℝ),
      Tendsto (orderedRectangleLaw y rank hN) atTop (𝓝 P) ∧
      ∀ a : Fin (k * r) → ℝ, ∃ p : ℝ≥0∞,
        Tendsto (fun m => (orderedRectangleLaw y rank hN m :
          Measure (Fin (k * r) → ℝ)) (pi univ (fun i => Iic (a i)))) atTop (𝓝 p) ∧
        ((∀ i, (P : Measure (Fin (k * r) → ℝ)) {x | x i = a i} = 0) →
          p = (P : Measure (Fin (k * r) → ℝ)) (pi univ (fun i => Iic (a i)))) := by
  classical
  -- Select the existing rectangle limits at every corner.
  choose p hp using tendsto_orderedRectangleLaw_lower_rectangle y hy rank hN
  -- Tightness and the rectangle limits identify the full weak limit.
  obtain ⟨P, hP, hcompat⟩ :=
    exists_tendsto_probabilityMeasure_of_lower_rectangles (orderedRectangleLaw y rank hN) p ht hp
  exact ⟨P, hP, fun a => ⟨p a, hp a, hcompat a⟩⟩

/-- The actual ordered-grid laws converge weakly in the DOV `T:airy-line`
normalization, the finite-grid H2 conclusion of Corwin–Hammond Proposition 3.12.
The author-approved proof route uses the accepted fixed-rank upper and lower
tails for tightness and the accepted lower-rectangle probability limits to
identify subsequential limits. Proposition 3.12 instead extracts ordered
particles from a limiting determinantal point process. Rectangle limits agree
with the limit law at continuity corners. DOV `T:airy-line` specifies the
scaling and underlying path-space target; this theorem establishes the finite
grid result. -/
theorem ordered_grid_weak_limit {k r N : ℕ} (y : Fin k → ℝ) (hy : StrictMono y)
    (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1) :
    ∃ P : ProbabilityMeasure (Fin (k * r) → ℝ),
      Tendsto (orderedRectangleLaw y rank hN) atTop (𝓝 P) ∧
      ∀ a : Fin (k * r) → ℝ, ∃ p : ℝ≥0∞,
        Tendsto (fun m => (orderedRectangleLaw y rank hN m :
          Measure (Fin (k * r) → ℝ)) (pi univ (fun i => Iic (a i)))) atTop (𝓝 p) ∧
        ((∀ i, (P : Measure (Fin (k * r) → ℝ)) {x | x i = a i} = 0) →
          p = (P : Measure (Fin (k * r) → ℝ)) (pi univ (fun i => Iic (a i)))) := by
  -- The coordinate tails and finite prefixes imply joint tightness.
  have ht := isTightMeasureSet_countable_pi_of_marginals (fun _ : Fin (k * r) => ℝ)
    (range (orderedRectangleLaw y rank hN)) (by
      intro a
      simpa only [Set.image, Set.range, mem_ofPred_eq, exists_exists_eq_and] using
        ordered_grid_coordinate_tight y rank hN a)
  have ht' : IsTightMeasureSet (range fun m => (orderedRectangleLaw y rank hN m).toMeasure) := by
    simpa only [Set.image, Set.range, mem_ofPred_eq, exists_exists_eq_and] using ht
  -- Lower-rectangle convergence then determines the entire weak limit.
  exact ordered_grid_limit_of_tight y hy rank hN ht'

end PathLaws.DL

end
