/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Joint.Configuration

/-! Counts on arbitrary (also overlapping) measurable detectors on the SAME realized tuple;
the cylinder law is projectively consistent under every reindexing. Distinct disjoint
detectors add exactly when merged. -/

@[expose] public section
noncomputable section
open MeasureTheory Finset
namespace C182Joint
variable {X : Type*} [MeasurableSpace X]
/-- Count configuration entries in a detector set, with multiplicity. -/
def hits (B : Set X) (p : Config X) : ℕ :=
  ∑ i, B.indicator (fun _ => 1) (p.2 i)
theorem hits_measurable {B : Set X} (hB : MeasurableSet B) : Measurable (hits B) := by
  apply config_measurable; intro n
  change Measurable (fun x : Fin n → X => ∑ i, B.indicator (fun _ => (1:ℕ)) (x i))
  exact Finset.measurable_fun_sum Finset.univ (fun i _ =>
    (Measurable.indicator (measurable_const (a:= (1:ℕ))) hB).comp (measurable_pi_apply i))
omit [MeasurableSpace X] in
theorem hits_univ (p : Config X) : hits Set.univ p = p.1 := by simp [hits]
omit [MeasurableSpace X] in
theorem hits_disjoint_union {A B : Set X} (h : Disjoint A B) (p : Config X) :
    hits (A∪B) p = hits A p + hits B p := by
  classical
  unfold hits; rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _
  by_cases a : p.2 i ∈ A
  · have b := Set.disjoint_left.mp h a
    simp [a,b]
  · by_cases b : p.2 i ∈ B <;> simp [a,b]
/-- The vector of counts for a family of detectors on a single configuration. -/
def counts {m} (W : Fin m → Set X) (p : Config X) (i : Fin m) := hits (W i) p
theorem counts_measurable {m} {W : Fin m → Set X} (hW : ∀ i, MeasurableSet (W i)) :
    Measurable (counts W) := Measurable.of_eval fun i => hits_measurable (hW i)
/-- Push forward the configuration measure to the joint vector of detector counts. -/
def detectorLaw (P : Measure (Config X)) {m} (W : Fin m → Set X) : Measure (Fin m → ℕ) :=
  P.map (counts W)
theorem detector_probability {P : Measure (Config X)} [IsProbabilityMeasure P] {m}
    {W : Fin m → Set X} (hW : ∀ i, MeasurableSet (W i)) : IsProbabilityMeasure (detectorLaw P
        W) := by
  constructor
  simp [detectorLaw, Measure.map_apply (counts_measurable hW) MeasurableSet.univ]
theorem detector_reindex (P : Measure (Config X)) {m n}
    {W : Fin m → Set X} (hW : ∀ i, MeasurableSet (W i)) (j : Fin n → Fin m) :
    (detectorLaw P W).map (fun k => k ∘ j) = detectorLaw P (W ∘ j) := by
  exact Measure.map_map (Measurable.of_eval fun i => measurable_pi_apply (j i)) (counts_measurable
      hW)
end C182Joint
