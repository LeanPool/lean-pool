/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import LeanPool.KPZDirectedLandscape.Brownian.Extension.CylinderContinuity
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent

/-! Extension of consistent finite-dimensional probability marginals on standard Borel
spaces to the product measurable space. -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZDirectedLandscape.Brownian

private theorem projective_content_sigma_subadditive
    {ι : Type*} {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    [∀ i, StandardBorelSpace (E i)]
    (P : ∀ J : Finset ι, Measure (∀ i : J, E i)) [∀ J, IsProbabilityMeasure (P J)]
    (hP : IsProjectiveMeasureFamily P) :
    (projectiveFamilyContent hP).IsSigmaSubadditive := by
  refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum isSetRing_measurableCylinders ?_
  intro f hf hUf hdisj
  refine addContent_iUnion_eq_sum_of_tendsto_zero isSetRing_measurableCylinders
    (projectiveFamilyContent hP) (fun _ _ => projectiveFamilyContent_ne_top hP) ?_ hf hUf hdisj
  intro s hs hmono hempty
  let J (n : ℕ) := measurableCylinders.finset (hs n)
  let A (n : ℕ) : Set (∀ i : J n, E i) := measurableCylinders.set (hs n)
  have hA (n : ℕ) : MeasurableSet (A n) := measurableCylinders.measurableSet (hs n)
  have hrepr (n : ℕ) : s n = cylinder (J n) (A n) := measurableCylinders.eq_cylinder (hs n)
  have hmono' : Antitone (fun n => cylinder (J n) (A n)) := by
    intro i j hij
    change cylinder (J j) (A j) ⊆ cylinder (J i) (A i)
    rw [← hrepr j, ← hrepr i]
    exact hmono hij
  simp_rw [hrepr] at hempty ⊢
  simp_rw [projectiveFamilyContent_cylinder hP (hA _)]
  exact tendsto_projective_cylinder_mass_of_antitone P hP J A hA hmono' hempty

/-- A projective family of finite-dimensional probability measures on standard Borel
spaces has a unique probability limit on the product sigma algebra. -/
theorem existsUnique_projective_limit_probability_measure
    {ι : Type*} {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    [∀ i, StandardBorelSpace (E i)]
    (P : ∀ J : Finset ι, Measure (∀ i : J, E i)) [∀ J, IsProbabilityMeasure (P J)]
    (hP : IsProjectiveMeasureFamily P) :
    ∃! μ : ProbabilityMeasure (∀ i, E i), IsProjectiveLimit (μ : Measure (∀ i, E i)) P := by
  let m := projectiveFamilyContent hP
  have hm := projective_content_sigma_subadditive P hP
  let μ : Measure (∀ i, E i) := m.measure isSetSemiring_measurableCylinders
    generateFrom_measurableCylinders.symm.le hm
  have hμc (J : Finset ι) (A : Set (∀ i : J, E i)) (hA : MeasurableSet A) :
      μ (cylinder J A) = P J A :=
    (m.measure_eq isSetSemiring_measurableCylinders generateFrom_measurableCylinders.symm hm
      (cylinder_mem_measurableCylinders J A hA)).trans (projectiveFamilyContent_cylinder hP hA)
  have hμ : IsProjectiveLimit μ P := by
    intro J
    ext A hA
    have hrestrict : Measurable (J.restrict (π := E)) :=
      .of_eval fun _ => measurable_pi_apply _
    rw [Measure.map_apply hrestrict hA]
    exact hμc J A hA
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  refine ⟨⟨μ, inferInstance⟩, hμ, fun ν hν => ?_⟩
  exact ProbabilityMeasure.toMeasure_injective (hν.unique hμ)

end KPZDirectedLandscape.Brownian
