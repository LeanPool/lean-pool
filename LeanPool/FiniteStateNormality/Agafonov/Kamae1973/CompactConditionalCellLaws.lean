/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactNormalityReconstruction

/-!
# Conditional laws on finite quantization cells

Each cell of a finite quantization carries its normalized restriction of the
ambient probability measure when that cell has positive mass. A zero-mass
cell is assigned a Dirac probability at a chosen point of that nonempty
fiber. These conditional laws are supported on their cells and reconstruct
the original measure as a finite mixture. This is the conditional-cell step
in Kamae (1973), compact-metric reduction, Section 2.3, pp. 123–124.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open MeasureTheory
open scoped ENNReal
open scoped BigOperators

/-- Choose a point in each fiber of a finite quantization.
Surjectivity guarantees a representative even for a zero-mass cell.
Kamae (1973), compact-metric reduction, Section 2.3, pp. 123–124. -/
noncomputable def quantizationFiberPoint
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    (a : Fin q.size) : X :=
  Classical.choose (q.onto a)

/-- The chosen representative has the prescribed quantization label.
Kamae (1973), compact-metric reduction, Section 2.3, pp. 123–124. -/
theorem quantizationFiberPoint_code
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    (a : Fin q.size) :
    q.code (quantizationFiberPoint q a) = a := by
  exact Classical.choose_spec (q.onto a)

/-- The conditional probability carried by one quantization cell.
Positive-mass cells receive the normalized restriction of the original
measure; zero-mass cells receive a Dirac probability at their chosen
representative. Kamae (1973), compact-metric reduction, Section 2.3,
pp. 123–124. -/
noncomputable def conditionalCellMeasure
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (P : Measure X)
    (q : CompactQuantization X P) (a : Fin q.size) :
    Measure X :=
  if P (quantizationCell q a) = 0 then
    Measure.dirac (quantizationFiberPoint q a)
  else
    (P (quantizationCell q a))⁻¹ •
      P.restrict (quantizationCell q a)

/-- Every quantization cell is measurable, since its label map is measurable
and a singleton in the finite label space is measurable. -/
private theorem conditionalCell_measurable
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    (a : Fin q.size) :
    MeasurableSet (quantizationCell q a) := by
  exact q.measurable_code (MeasurableSet.singleton a)

/-- Distinct fibers of a quantization are disjoint. -/
private theorem conditionalCell_pairwise_disjoint
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P) :
    Pairwise (Function.onFun Disjoint (fun a : Fin q.size => quantizationCell q a)) := by
  intro a b hab
  refine Set.disjoint_left.mpr ?_
  intro x hxa hxb
  change q.code x = a at hxa
  change q.code x = b at hxb
  exact hab (hxa.symm.trans hxb)

/-- The fibers of a surjective quantization cover the alphabet. -/
private theorem conditionalCell_iUnion_eq_univ
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P) :
    (⋃ a : Fin q.size, quantizationCell q a) = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    refine Set.mem_iUnion.mpr ⟨q.code x, ?_⟩
    change q.code x = q.code x
    rfl

/-- Every conditional cell law is a probability measure. In the zero-mass
case this is the probability property of a Dirac measure; otherwise it is
the normalization identity for the restricted measure. Kamae (1973),
compact-metric reduction, Section 2.3, pp. 123–124. -/
theorem conditionalCellMeasure_probability
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P) (a : Fin q.size) :
    IsProbabilityMeasure (conditionalCellMeasure P q a) := by
  classical
  by_cases hzero : P (quantizationCell q a) = 0
  · rw [conditionalCellMeasure, ite_eq_left hzero]
    infer_instance
  · have hfinite : P (quantizationCell q a) ≠ ∞ :=
      measure_ne_top P (quantizationCell q a)
    refine ⟨?_⟩
    rw [conditionalCellMeasure, ite_eq_right hzero]
    simp only [FunLike.coe_smul, Pi.smul_apply, MeasurableSet.univ,
      Measure.restrict_apply, Set.univ_inter, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hzero hfinite

/-- A conditional cell law gives zero mass to the complement of its cell.
For zero-mass cells this follows from the chosen representative; for
positive-mass cells it follows from restriction. Kamae (1973),
compact-metric reduction, Section 2.3, pp. 123–124. -/
theorem conditionalCellMeasure_support
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (P : Measure X)
    (q : CompactQuantization X P) (a : Fin q.size) :
    (conditionalCellMeasure P q a)
      (quantizationCell q a)ᶜ = 0 := by
  classical
  have hcell : MeasurableSet (quantizationCell q a) :=
    conditionalCell_measurable q a
  have hcompl : MeasurableSet (quantizationCell q a)ᶜ := hcell.compl
  have hpoint : quantizationFiberPoint q a ∈ quantizationCell q a := by
    change q.code (quantizationFiberPoint q a) = a
    exact quantizationFiberPoint_code q a
  by_cases hzero : P (quantizationCell q a) = 0
  · rw [conditionalCellMeasure, ite_eq_left hzero]
    rw [Measure.dirac_apply' _ hcompl]
    simp [hpoint]
  · rw [conditionalCellMeasure, ite_eq_right hzero]
    simp only [FunLike.coe_smul, Pi.smul_apply]
    rw [Measure.restrict_apply hcompl]
    simp

/-- Weighting a conditional cell law by the mass of its cell recovers the
restriction of the original measure to that cell. This identity includes
zero-mass cells. Kamae (1973), compact-metric reduction, Section 2.3,
pp. 123–124. -/
private theorem conditionalCellMeasure_weighted_eq_restrict
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P) (a : Fin q.size) :
    P (quantizationCell q a) • conditionalCellMeasure P q a =
      P.restrict (quantizationCell q a) := by
  classical
  by_cases hzero : P (quantizationCell q a) = 0
  · simpa [hzero] using (Measure.restrict_eq_zero.mpr hzero).symm
  · have hfinite : P (quantizationCell q a) ≠ ∞ :=
      measure_ne_top P (quantizationCell q a)
    calc
      P (quantizationCell q a) • conditionalCellMeasure P q a =
          P (quantizationCell q a) •
            ((P (quantizationCell q a))⁻¹ •
              P.restrict (quantizationCell q a)) := by
        rw [conditionalCellMeasure, ite_eq_right hzero]
      _ = (P (quantizationCell q a) *
            (P (quantizationCell q a))⁻¹) •
              P.restrict (quantizationCell q a) := by
        rw [smul_smul]
      _ = (1 : ℝ≥0∞) • P.restrict (quantizationCell q a) := by
        rw [mul_comm (P (quantizationCell q a))
            ((P (quantizationCell q a))⁻¹),
          ENNReal.inv_mul_cancel hzero hfinite]
      _ = P.restrict (quantizationCell q a) := by
        simp

/-- The original probability measure is the finite mixture of its
conditional cell laws, weighted by the masses of the quantization cells.
The proof uses the measurable disjoint partition into fibers. Kamae (1973),
compact-metric reduction, Section 2.3, pp. 123–124. -/
theorem conditionalCellMeasure_mixture
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P) :
    P = ∑ a : Fin q.size,
      P (quantizationCell q a) • conditionalCellMeasure P q a := by
  classical
  have hcellMeas :
      ∀ a : Fin q.size, MeasurableSet (quantizationCell q a) :=
    fun a => conditionalCell_measurable q a
  have hdecomp :
      P = ∑ a : Fin q.size, P.restrict (quantizationCell q a) := by
    calc
      P = P.restrict Set.univ := by simp
      _ = P.restrict (⋃ a : Fin q.size, quantizationCell q a) := by
        rw [conditionalCell_iUnion_eq_univ q]
      _ = Measure.sum (fun a : Fin q.size =>
            P.restrict (quantizationCell q a)) := by
        exact Measure.restrict_iUnion
          (conditionalCell_pairwise_disjoint q) hcellMeas
      _ = ∑ a : Fin q.size, P.restrict (quantizationCell q a) := by
        simp
  calc
    P = ∑ a : Fin q.size, P.restrict (quantizationCell q a) := hdecomp
    _ = ∑ a : Fin q.size,
        P (quantizationCell q a) • conditionalCellMeasure P q a := by
      apply Finset.sum_congr rfl
      intro a ha
      exact (conditionalCellMeasure_weighted_eq_restrict P q a).symm

end Agafonov.Kamae1973
