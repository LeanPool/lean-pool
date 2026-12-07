/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactQuantizationFamily
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.Statements
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.OuterMeasure
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Compact Quantization Law
-/

@[expose] public section

namespace Agafonov.Kamae1973

open MeasureTheory
open scoped BigOperators ENNReal

/-- The probability mass assigned to one fiber of a finite continuity
quantization. Kamae (1973), pp. 121–124, compact-alphabet reduction. -/
noncomputable def quantizationMass
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    (a : Fin q.size) : ℝ :=
  (P (quantizationCell q a)).toReal

private theorem quantizationCell_measurable
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    (a : Fin q.size) :
    MeasurableSet (quantizationCell q a) := by
  exact q.measurable_code (measurableSet_singleton a)

private theorem quantizationCell_disjoint
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    {a b : Fin q.size} (hab : a ≠ b) :
    Disjoint (quantizationCell q a) (quantizationCell q b) := by
  refine Set.disjoint_left.mpr ?_
  intro x hxa hxb
  change q.code x = a at hxa
  change q.code x = b at hxb
  exact hab (hxa.symm.trans hxb)

private theorem quantizationCell_pairwiseDisjoint
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P) :
    (Set.univ : Set (Fin q.size)).PairwiseDisjoint
      (fun a : Fin q.size => quantizationCell q a) := by
  intro a _ b _ hab
  exact quantizationCell_disjoint q hab

private theorem quantizationCell_iUnion_eq_univ
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P) :
    (⋃ a : Fin q.size, quantizationCell q a) = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    exact Set.mem_iUnion.mpr ⟨q.code x, rfl⟩

/-- Every quantization fiber has a nonnegative real mass, including fibers
of measure zero. Kamae (1973), pp. 121–124. -/
theorem quantizationMass_nonneg
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    (a : Fin q.size) :
    0 ≤ quantizationMass q a := by
  exact ENNReal.toReal_nonneg

/-- The masses of all fibers of a finite quantization sum to one.
The proof uses the measurable disjoint fiber partition of the alphabet.
Kamae (1973), pp. 121–124. -/
theorem quantizationMass_sum
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P) :
    (∑ a : Fin q.size, quantizationMass q a) = 1 := by
  classical
  have hsumMeasure :
      (∑ a : Fin q.size, P (quantizationCell q a)) = 1 := by
    calc
      (∑ a : Fin q.size, P (quantizationCell q a)) =
          P (⋃ a : Fin q.size, quantizationCell q a) := by
        symm
        simpa using
          (measure_biUnion_finset
            (s := (Finset.univ : Finset (Fin q.size)))
            (f := fun a : Fin q.size => quantizationCell q a)
            (by simpa using quantizationCell_pairwiseDisjoint q)
            (fun a _ha => quantizationCell_measurable q a))
      _ = 1 := by
        rw [quantizationCell_iUnion_eq_univ q]
        simp
  have hfinite :
      ∀ a ∈ (Finset.univ : Finset (Fin q.size)),
        P (quantizationCell q a) ≠ ∞ := by
    intro a ha
    apply ne_of_lt
    calc
      P (quantizationCell q a) ≤ P Set.univ :=
        measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ < ∞ := by simp
  unfold quantizationMass
  calc
    (∑ a : Fin q.size, (P (quantizationCell q a)).toReal) =
        (∑ a : Fin q.size, P (quantizationCell q a)).toReal := by
      symm
      simpa using
        (ENNReal.toReal_sum
          (s := (Finset.univ : Finset (Fin q.size)))
          (f := fun a : Fin q.size => P (quantizationCell q a))
          hfinite)
    _ = 1 := by simp [hsumMeasure]

/-- The finite probability vector induced by the cells of a compact
quantization. Zero-mass cells are retained. Kamae (1973), pp. 121–124. -/
noncomputable def quantizationLetterLaw
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P) : LetterDistribution q.size where
  prob := quantizationMass q
  nonneg := quantizationMass_nonneg q
  sum_eq_one := quantizationMass_sum P q

/-- A quantization with two positive-mass fibers induces a non-point-mass
finite letter law. Kamae (1973), pp. 121–124. -/
theorem quantizationLetterLaw_nonpoint
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (hq : NontrivialQuantization q) :
    ¬ IsPointMass (quantizationLetterLaw P q) := by
  intro hpoint
  rcases hpoint with ⟨c, hc⟩
  change quantizationMass q c = 1 at hc
  have hmass : P (quantizationCell q c) = 1 := by
    exact (ENNReal.toReal_eq_one_iff _).mp (by simpa [quantizationMass] using hc)
  rcases hq with ⟨a, b, hab, ha, hb⟩
  by_cases hac : c = a
  · subst c
    have hdisj := quantizationCell_disjoint q hab
    have hsub : quantizationCell q b ⊆ (quantizationCell q a)ᶜ := by
      intro x hxb hxa
      exact (Set.disjoint_left.mp hdisj) hxa hxb
    have hcomp : P (quantizationCell q a)ᶜ = 0 := by
      rw [prob_compl_eq_one_sub (quantizationCell_measurable q a), hmass]
      simp
    have hzero : P (quantizationCell q b) = 0 := by
      apply le_antisymm
      · exact (measure_mono hsub).trans_eq hcomp
      · exact bot_le
    exact (ne_of_gt hb) hzero
  · have hdisj := quantizationCell_disjoint q hac
    have hsub : quantizationCell q a ⊆ (quantizationCell q c)ᶜ := by
      intro x hxa hxc
      exact (Set.disjoint_left.mp hdisj) hxc hxa
    have hcomp : P (quantizationCell q c)ᶜ = 0 := by
      rw [prob_compl_eq_one_sub (quantizationCell_measurable q c), hmass]
      simp
    have hzero : P (quantizationCell q a) = 0 := by
      apply le_antisymm
      · exact (measure_mono hsub).trans_eq hcomp
      · exact bot_le
    exact (ne_of_gt ha) hzero

end Agafonov.Kamae1973
