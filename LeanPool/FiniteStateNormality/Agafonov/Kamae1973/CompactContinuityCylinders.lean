/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactQuantizationAlgebra
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Topology.Continuous
public import Mathlib.Basic.ENNReal.BigOperators

/-!
# Compact Continuity Cylinders
-/

@[expose] public section

namespace Agafonov.Kamae1973

open MeasureTheory Topology
open scoped BigOperators ENNReal

/-- The length-r cylinder of words whose coordinates have the prescribed
quantization labels. This is the finite-coordinate cylinder used in the
compact-alphabet reduction of Kamae (1973), Section 1, pp. 121–124. -/
def quantizationCylinder
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    (r : ℕ) (u : Fin r → Fin q.size) :
    Set (Fin r → X) :=
  {w | quantizeWindow q w = u}

/-- Express a quantization cylinder as the rectangle of its coordinate
fibers. This is the finite-window coding identity in Kamae (1973),
Section 1, pp. 121–124. -/
private theorem quantizationCylinder_eq_pi
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    (r : ℕ) (u : Fin r → Fin q.size) :
    quantizationCylinder q r u =
      Set.pi Set.univ (fun i : Fin r => quantizationCell q (u i)) := by
  ext w
  simp only [Set.mem_pi, Set.mem_univ, forall_const]
  exact funext_iff

/-- Express a quantization cylinder as a finite intersection of coordinate
preimages. This is the coordinate description of the same finite cylinder
in Kamae (1973), Section 1, pp. 121–124. -/
private theorem quantizationCylinder_eq_biInter
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    (r : ℕ) (u : Fin r → Fin q.size) :
    quantizationCylinder q r u =
      ⋂ i ∈ (Finset.univ : Finset (Fin r)),
        (Function.eval i) ⁻¹' quantizationCell q (u i) := by
  ext w
  simp only [Finset.mem_univ, Set.iInter_true, Set.mem_iInter, Set.mem_preimage, Function.eval]
  exact funext_iff

/-- A finite intersection of sets with null frontiers again has null
frontier. This is the finite-boundary step for cylinders in Kamae (1973),
Section 1, pp. 121–124. -/
private theorem null_frontier_finiteInter
    {X I : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (P : Measure X) (A : I → Set X)
    (hA : ∀ i, P (frontier (A i)) = 0)
    (s : Finset I) :
    P (frontier (⋂ i ∈ s, A i)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert i s hi ih =>
      rw [Finset.set_biInter_insert]
      exact null_frontier_inter (hA i) ih

/-- The boundary of a coordinate fiber in the product is null. The
coordinate projection is continuous, and its marginal under the finite
product law is the original law. Kamae (1973), Section 1, pp. 121–124. -/
private theorem quantizationCylinderCoordinate_frontier_null
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (r : ℕ) (u : Fin r → Fin q.size) (i : Fin r) :
    Measure.pi (fun _ : Fin r => P)
      (frontier ((Function.eval i) ⁻¹' quantizationCell q (u i))) = 0 := by
  have hcell : P (frontier (quantizationCell q (u i))) = 0 := by
    exact q.null_frontier (u i)
  have hpreimage :
      Measure.pi (fun _ : Fin r => P)
        ((Function.eval i) ⁻¹' frontier (quantizationCell q (u i))) = 0 :=
    Measure.pi_eval_preimage_null
      (μ := fun _ : Fin r => P) hcell
  have hcont : Continuous (fun w : Fin r → X => w i) := continuous_apply i
  have hsub :
      frontier ((fun w : Fin r → X => w i) ⁻¹' quantizationCell q (u i)) ⊆
        (fun w : Fin r → X => w i) ⁻¹' frontier (quantizationCell q (u i)) :=
    hcont.frontier_preimage_subset (quantizationCell q (u i))
  exact measure_mono_null hsub hpreimage

/-- The product of the cell masses is the Bernoulli mass of the
corresponding finite label word. Kamae (1973), Section 1, pp. 121–124. -/
private theorem quantizationCylinder_product_eq_wordMass
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (r : ℕ) (u : Fin r → Fin q.size) :
    (∏ i : Fin r, P (quantizationCell q (u i))) =
      ENNReal.ofReal
        ((quantizationLetterLaw P q).wordMass (List.ofFn u)) := by
  calc
    (∏ i : Fin r, P (quantizationCell q (u i))) =
        ∏ i : Fin r, ENNReal.ofReal (quantizationMass q (u i)) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact (ENNReal.ofReal_toReal
        (measure_ne_top P (quantizationCell q (u i)))).symm
    _ = ENNReal.ofReal (∏ i : Fin r, quantizationMass q (u i)) := by
      symm
      exact ENNReal.ofReal_prod_of_nonneg
        (s := Finset.univ)
        (f := fun i : Fin r => quantizationMass q (u i))
        (fun i hi => quantizationMass_nonneg q (u i))
    _ = ENNReal.ofReal
        ((quantizationLetterLaw P q).wordMass (List.ofFn u)) := by
      congr 1
      simp [quantizationLetterLaw]

/-- Every finite quantization cylinder is measurable. This is the finite
product measurability of the continuity cells in Kamae (1973), Section 1,
pp. 121–124. -/
theorem quantizationCylinder_measurable
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    (r : ℕ) (u : Fin r → Fin q.size) :
    MeasurableSet (quantizationCylinder q r u) := by
  rw [quantizationCylinder_eq_pi]
  exact MeasurableSet.pi Set.countable_univ
    (fun i hi => q.measurable_code (measurableSet_singleton (u i)))

/-- Every finite quantization cylinder has null frontier under the finite
product probability. This is the continuity-cylinder boundary estimate in
Kamae (1973), Section 1, pp. 121–124. -/
theorem quantizationCylinder_null_frontier
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (r : ℕ) (u : Fin r → Fin q.size) :
    (Measure.pi (fun _ : Fin r => P))
      (frontier (quantizationCylinder q r u)) = 0 := by
  rw [quantizationCylinder_eq_biInter]
  exact null_frontier_finiteInter
    (Measure.pi (fun _ : Fin r => P))
    (fun i : Fin r => (Function.eval i) ⁻¹' quantizationCell q (u i))
    (fun i => quantizationCylinderCoordinate_frontier_null P q r u i)
    Finset.univ

/-- The product measure of a quantization cylinder is the Bernoulli
probability of its finite label word. This is the cylinder-mass identity
in Kamae (1973), Section 1, pp. 121–124. -/
theorem quantizationCylinder_measure
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (r : ℕ) (u : Fin r → Fin q.size) :
    (Measure.pi (fun _ : Fin r => P))
      (quantizationCylinder q r u) =
        ENNReal.ofReal ((quantizationLetterLaw P q).wordMass
          (List.ofFn u)) := by
  rw [quantizationCylinder_eq_pi, Measure.pi_pi]
  exact quantizationCylinder_product_eq_wordMass P q r u

end Agafonov.Kamae1973
