/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactContinuitySpheres
public import Mathlib.MeasureTheory.Measure.Support

/-!
# A nontrivial continuity ball for a compact Borel probability

The support of a non-Dirac probability on a compact metric space contains
two distinct points. Choosing a sufficiently small ball about one support
point, with a null frontier, gives a Borel set with probability strictly
between zero and one. This is the initial continuity-partition construction
in Kamae (1973), Theorem 4, as detailed in the compact-metric reduction.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open MeasureTheory Set Metric
open scoped ENNReal

/-- A probability supported by one point is the Dirac probability there.
This is the support nondegeneracy step for Kamae (1973), Theorem 4. -/
private theorem eq_dirac_of_support_subset_singleton
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (x : X) (hsupp : P.support ⊆ ({x} : Set X)) :
    P = Measure.dirac x := by
  have hnull : P (({x} : Set X)ᶜ) = 0 := by
    apply le_antisymm
    · calc
        P (({x} : Set X)ᶜ) ≤ P (P.supportᶜ) :=
          P.mono (Set.compl_subset_compl.mpr hsupp)
        _ = 0 := P.measure_compl_support
    · exact zero_le
  apply Measure.ext
  intro s hs
  by_cases hxs : x ∈ s
  · have hsub : sᶜ ⊆ ({x} : Set X)ᶜ :=
      Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hxs)
    have hzero : P sᶜ = 0 := by
      apply le_antisymm
      · exact (P.mono hsub).trans_eq hnull
      · exact zero_le
    calc
      P s = P Set.univ := measure_of_measure_compl_eq_zero hzero
      _ = 1 := measure_univ
      _ = Measure.dirac x s := (Measure.dirac_apply_of_mem hxs).symm
  · have hsub : s ⊆ ({x} : Set X)ᶜ := by
      intro y hy
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using
        (show y ≠ x by
          intro h
          exact hxs (h ▸ hy))
    have hzero : P s = 0 := by
      apply le_antisymm
      · exact (P.mono hsub).trans_eq hnull
      · exact zero_le
    rw [hzero]
    simp [Measure.dirac_apply, hxs]

/-- A non-Dirac compact Borel probability has two distinct support
points. This is the starting geometric fact in Kamae (1973),
Theorem 4's compact-metric reduction. -/
private theorem exists_distinct_support_points
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (hP : ¬ IsDiracMeasure P) :
    ∃ x y : X, x ∈ P.support ∧ y ∈ P.support ∧ x ≠ y := by
  have hnonzero : P ≠ 0 := by
    intro hzero
    have huniv : P Set.univ = (1 : ℝ≥0∞) := measure_univ
    simp [hzero] at huniv
  obtain ⟨x, hx⟩ := P.nonempty_support hnonzero
  have hy : ∃ y : X, y ∈ P.support ∧ y ≠ x := by
    by_contra hnone
    have hsupp : P.support ⊆ ({x} : Set X) := by
      intro y hy
      by_contra hny
      have hne : y ≠ x := by simpa using hny
      exact hnone ⟨y, hy, hne⟩
    exact hP ⟨x, eq_dirac_of_support_subset_singleton P x hsupp⟩
  obtain ⟨y, hy, hyx⟩ := hy
  exact ⟨x, y, hx, hy, hyx.symm⟩

/-- A non-Dirac probability admits a ball whose boundary has zero
measure, whose interior has positive probability, and whose complement
also has positive probability. Kamae (1973), Theorem 4, compact-metric
continuity-partition step. -/
theorem exists_nontrivial_continuity_ball
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (hP : ¬ IsDiracMeasure P) :
    ∃ (x : X) (r : ℝ), 0 < r ∧
      P (frontier (Metric.ball x r)) = 0 ∧
      0 < P (Metric.ball x r) ∧
      P (Metric.ball x r) < 1 := by
  obtain ⟨x, y, hx, hy, hxy⟩ :=
    exists_distinct_support_points P hP
  have hdist : 0 < dist x y := dist_pos.mpr hxy
  let ε : ℝ := dist x y / 2
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  obtain ⟨r, ⟨hrpos, hrsmall⟩, hfrontier⟩ :=
    exists_null_frontier_thickening P ({x} : Set X) hε
  have hnull : P (frontier (Metric.ball x r)) = 0 := by
    simpa only [Metric.thickening_singleton] using hfrontier
  have hxpos : 0 < P (Metric.ball x r) :=
    (Measure.mem_support_iff_forall x).mp hx _
      (Metric.ball_mem_nhds x hrpos)
  have hypos : 0 < P (Metric.ball y ε) :=
    (Measure.mem_support_iff_forall y).mp hy _
      (Metric.ball_mem_nhds y hε)
  have hsep : r + ε ≤ dist x y := by
    dsimp [ε] at hrsmall ⊢
    linarith
  have hdisj : Disjoint (Metric.ball x r) (Metric.ball y ε) :=
    Metric.ball_disjoint_ball hsep
  have hsubset : Metric.ball y ε ⊆ (Metric.ball x r)ᶜ := by
    intro z hz
    exact fun hxz => (Set.disjoint_left.mp hdisj) hxz hz
  have hle : P (Metric.ball x r) ≤ (1 : ℝ≥0∞) := by
    calc
      P (Metric.ball x r) ≤ P Set.univ := P.mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hlt : P (Metric.ball x r) < (1 : ℝ≥0∞) := by
    by_contra hnot
    have hfull : P (Metric.ball x r) = 1 :=
      le_antisymm hle (le_of_not_gt hnot)
    have hzero : P ((Metric.ball x r)ᶜ) = 0 := by
      rw [measure_compl Metric.isOpen_ball.measurableSet (measure_ne_top P _)]
      rw [measure_univ, hfull]
      simp
    have hyzero : P (Metric.ball y ε) = 0 := by
      apply le_antisymm
      · exact (P.mono hsubset).trans_eq hzero
      · exact zero_le
    exact (ne_of_gt hypos) hyzero
  exact ⟨x, r, hrpos, hnull, hxpos, hlt⟩

end Agafonov.Kamae1973
