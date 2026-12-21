/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Melon jump fixed rank tightness -/

@[expose] public section

namespace PathLaws.DL

open MeasureTheory Set Filter
open scoped ENNReal

/-- DOV L:zk-unif-bound, final fixed-rank tightness step. An eventual lower-tail
bound at some larger rank transfers by monotone jump ordering, and compactness
handles the finitely many measures before the eventual estimate applies. -/
theorem melon_fixed_rank_tightness {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, ProbabilityMeasure (Ω n)) (Z : ∀ n, ℕ → Ω n → ℝ)
    (hZ : ∀ n k, Measurable (Z n k)) (j : ℕ) (y : ℝ)
    (horder : ∀ᶠ n in atTop, ∀ k, j ≤ k → k < n →
      ∀ ω, Z n k ω ≤ Z n j ω ∧ Z n j ω ≤ y)
    (hlower : ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ k : ℕ, j ≤ k ∧ ∃ L : ℝ, ∀ᶠ n in atTop,
        (P n : Measure (Ω n)) {ω | Z n k ω < L} ≤ ε) :
    IsTightMeasureSet (Set.range fun n =>
      ((P n).map (Z n j)).toMeasure) := by
  let M (n : ℕ) : ProbabilityMeasure ℝ := (P n).map (Z n j)
  -- Each finite initial family is tight by repeated finite unions of singletons.
  have hpref (N : ℕ) : IsTightMeasureSet ((fun n => (M n).toMeasure) '' Iio N) := by
    induction N with
    | zero =>
        rw [show Iio (0 : ℕ) = ∅ by ext; simp, image_empty]
        exact (isTightMeasureSet_singleton (μ := (M 0).toMeasure)).subset (empty_subset _)
    | succ N ih =>
        refine ((isTightMeasureSet_singleton (μ := (M N).toMeasure)).union ih).subset ?_
        rintro _ ⟨n, hn, rfl⟩
        rcases (Nat.lt_succ_iff_lt_or_eq.mp hn) with hn | rfl
        · exact Or.inr ⟨n, hn, rfl⟩
        · exact Or.inl rfl
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr ?_
  intro ε hε
  -- Choose one larger rank and transfer its eventual lower-tail bound to rank j.
  obtain ⟨k, hjk, L, hL⟩ := hlower ε hε
  have htail : ∀ᶠ n in atTop, (M n).toMeasure (Icc L y)ᶜ ≤ ε := by
    filter_upwards [horder, hL, eventually_gt_atTop k] with n hn hnL hkn
    rw [show M n = (P n).map (Z n j) from rfl,
      ProbabilityMeasure.toMeasure_map, Measure.map_apply (hZ n j)
        isClosed_Icc.isOpen_compl.measurableSet]
    apply (measure_mono ?_).trans hnL
    intro ω hω
    have hb := hn k hjk hkn ω
    exact lt_of_le_of_lt hb.1 (lt_of_not_ge (fun hg => hω ⟨hg, hb.2⟩))
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  -- Enlarge the compact interval using compactness of the finite early family.
  obtain ⟨K, hK, hKM⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (hpref N) ε hε
  refine ⟨K ∪ Icc L y, hK.union isCompact_Icc, ?_⟩
  rintro _ ⟨n, rfl⟩
  change (M n).toMeasure (K ∪ Icc L y)ᶜ ≤ ε
  rcases lt_or_ge n N with hn | hn
  · exact (measure_mono (compl_subset_compl.mpr subset_union_left)).trans
      (hKM _ ⟨n, hn, rfl⟩)
  · exact (measure_mono (compl_subset_compl.mpr subset_union_right)).trans (hN n hn)

end PathLaws.DL
