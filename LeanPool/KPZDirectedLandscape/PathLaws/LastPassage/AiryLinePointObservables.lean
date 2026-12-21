/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

/-
Copyright 2026 Yuchen Liao. Apache-2.0 license; see
docs/airy-line-uniqueness/UPSTREAM-APACHE-2.0.txt.
SPDX-License-Identifier: Apache-2.0
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.LineEnsembleExterior
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Adapted from `SixVertexJams.AiryKernel` and
`SixVertexJams.AiryPointCounts` at commit f8bbc66a5d513a59247c13ac9effc37bc0d7af61.
These labeled observables underlie Aggarwal–Huang, Definition 2.4 and (2.1).
Distinct labels retain multiplicity even when their points coincide. -/

@[expose] public section

namespace PathLaws.LastPassage.AiryLinePointObservables

open MeasureTheory Set
open scoped ENNReal
open PathLaws.BrownianBridgeGibbs

noncomputable section

/-- The labeled point at a physical time in Aggarwal–Huang, Definition 2.4. -/
def labeledPoint (T : Finset ℝ) (L : LineEnsemble) (z : T × ℕ) : T × ℝ :=
  (z.1, L z.2 z.1.val)

open Classical in
/-- Ordered distinct labeled points underlying Aggarwal–Huang (2.1), adapted from
`SixVertexJams.Airy.sumDistinctPoints`. -/
def sumDistinctPoints (T : Finset ℝ) (n : ℕ) (L : LineEnsemble)
    (f : (Fin n → T × ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' z : Fin n → T × ℕ, if Function.Injective z then
    f (fun i => labeledPoint T L (z i)) else 0

open Classical in
/-- The labels of ensemble points belonging to a given region. -/
def regionLabels (T : Finset ℝ) (A : Set (T × ℝ)) (L : LineEnsemble) : Set (T × ℕ) :=
  {z | (z.1, L z.2 z.1.val) ∈ A}

open Classical in
/-- The number of labeled points, allowing infinitely many labels. -/
def regionCount (T : Finset ℝ) (A : Set (T × ℝ)) (L : LineEnsemble) : ℝ≥0∞ :=
  Measure.count (regionLabels T A L)

open Classical in
/-- The test for all entries of a tuple lying in the region. -/
def regionTupleTest (T : Finset ℝ) (A : Set (T × ℝ)) (n : ℕ) :
    (Fin n → T × ℝ) → ℝ≥0∞ :=
  (Set.univ.pi (fun _ : Fin n => A)).indicator fun _ => 1

open Classical in
/-- The region test for the labeled observables in Aggarwal–Huang (2.1) is measurable. -/
theorem measurable_regionTupleTest (T : Finset ℝ) (A : Set (T × ℝ))
    (hA : MeasurableSet A) (n : ℕ) : Measurable (regionTupleTest T A n) :=
  measurable_const.indicator (MeasurableSet.univ_pi fun _ => hA)

open Classical in
/-- The labeled sum in `SixVertexJams.Airy.sumDistinctPoints` is measurable. -/
theorem measurable_sumDistinctPoints (T : Finset ℝ) (n : ℕ)
    {f : (Fin n → T × ℝ) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun L : LineEnsemble => sumDistinctPoints T n L f) := by
  classical
  -- Each labeled point evaluation is measurable, and the sum is countable.
  unfold sumDistinctPoints
  apply Measurable.tsum
  intro z
  split_ifs
  · exact hf.comp (Measurable.of_eval fun i =>
      measurable_const.prodMk ((ContinuousMap.measurable_eval (z i).1.val).comp (measurable_pi_apply
        (z i).2)))
  · exact measurable_const

open Classical in
private def regionTuples (T : Finset ℝ) (A : Set (T × ℝ)) (L : LineEnsemble) (n : ℕ) :
    Set (Fin n → T × ℕ) :=
  {z | Function.Injective z ∧ ∀ i, z i ∈ regionLabels T A L}

open Classical in
private theorem sumDistinctPoints_regionTupleTest_eq_count (T : Finset ℝ) (A : Set (T × ℝ))
    (L : LineEnsemble) (n : ℕ) :
    sumDistinctPoints T n L (regionTupleTest T A n) = Measure.count (regionTuples T A L n) := by
  classical
  -- Convert the indicator sum to the count of admissible labeled tuples.
  have hMeas : MeasurableSet (regionTuples T A L n) :=
    (regionTuples T A L n).to_countable.measurableSet
  rw [← setLIntegral_one, ← lintegral_indicator hMeas, lintegral_count]
  unfold sumDistinctPoints regionTupleTest labeledPoint
  apply tsum_congr
  intro z
  by_cases hz : Function.Injective z
  · rw [ite_eq_left hz]
    have he : z ∈ regionTuples T A L n ↔
        (fun i => ((z i).1, L (z i).2 (z i).1.val)) ∈ Set.univ.pi (fun _ : Fin n => A) := by
      simp only [regionTuples, Set.mem_ofPred_eq, hz, true_and, Set.mem_univ_pi]
      rfl
    by_cases h : z ∈ regionTuples T A L n
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (he.mp h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (he.not.mp h)]
  · have h : z ∉ regionTuples T A L n := fun hmem => hz hmem.1
    rw [ite_eq_right hz, Set.indicator_of_notMem h]

open Classical in
/-- At one point, the sum in `SixVertexJams.Airy.sumDistinctPoints` is the region count. -/
theorem sumDistinctPoints_region_one (T : Finset ℝ) (A : Set (T × ℝ)) (L : LineEnsemble) :
    sumDistinctPoints T 1 L (regionTupleTest T A 1) = regionCount T A L := by
  classical
  -- A one-coordinate tuple is equivalent to its unique label.
  unfold sumDistinctPoints regionTupleTest labeledPoint regionCount
  have hMeas : MeasurableSet (regionLabels T A L) :=
    (regionLabels T A L).to_countable.measurableSet
  rw [← setLIntegral_one, ← lintegral_indicator hMeas, lintegral_count]
  let e : (Fin 1 → T × ℕ) ≃ T × ℕ := Equiv.funUnique (Fin 1) (T × ℕ)
  rw [← e.tsum_eq]
  apply tsum_congr
  intro z
  rw [ite_eq_left (Function.injective_of_subsingleton z)]
  have he : e z ∈ regionLabels T A L ↔
      (fun i => ((z i).1, L (z i).2 (z i).1.val)) ∈ Set.univ.pi (fun _ : Fin 1 => A) := by
    rw [Set.mem_univ_pi]
    constructor
    · intro h i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact h
    · exact fun h => h 0
  by_cases h : e z ∈ regionLabels T A L
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (he.mp h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (he.not.mp h)]

open Classical in
/-- The region count adapted from `SixVertexJams.Airy.regionCount` is measurable. -/
theorem measurable_regionCount (T : Finset ℝ) (A : Set (T × ℝ)) (hA : MeasurableSet A) :
    Measurable (regionCount T A) := by
  -- Reduce the count to the measurable one-point sum.
  rw [← show (fun L => sumDistinctPoints T 1 L (regionTupleTest T A 1)) = regionCount T A from
    funext (sumDistinctPoints_region_one T A)]
  exact measurable_sumDistinctPoints T 1 (measurable_regionTupleTest T A hA 1)

open Classical in
/-- On configurations with finitely many points in the region, the number
of ordered distinct tuples is the descending factorial of the point count, as in
`SixVertexJams.Airy.sumDistinctPoints_region_eq_descFactorial`. -/
theorem sumDistinctPoints_region_eq_descFactorial (T : Finset ℝ) (A : Set (T × ℝ))
    (L : LineEnsemble) (n : ℕ) (hL : (regionLabels T A L).Finite) :
    sumDistinctPoints T n L (regionTupleTest T A n) =
      ((regionLabels T A L).ncard.descFactorial n : ℝ≥0∞) := by
  classical
  let S := regionLabels T A L
  let U := regionTuples T A L n
  let : Fintype S := hL.fintype
  -- Admissible tuples are precisely embeddings into the finite label set.
  let e : U ≃ (Fin n ↪ S) :=
    { toFun := fun f =>
        ⟨fun i => ⟨f.val i, f.property.2 i⟩,
          fun _ _ h => f.property.1 (congrArg Subtype.val h)⟩
      invFun := fun f =>
        ⟨fun i => (f i).val, ⟨fun _ _ h => f.injective (Subtype.ext h), fun i => (f i).property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let : Fintype U := Fintype.ofEquiv _ e.symm
  have hU : U.Finite := Set.toFinite U
  -- Count embeddings using the descending factorial formula.
  rw [sumDistinctPoints_regionTupleTest_eq_count, Measure.count_apply_finite _ hU]
  congr 1
  rw [← Set.ncard_eq_toFinset_card U hU, Set.ncard_eq_toFinset_card' U, Set.toFinset_card,
    Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin,
    Set.ncard_eq_toFinset_card' S, Set.toFinset_card]

end

end PathLaws.LastPassage.AiryLinePointObservables
