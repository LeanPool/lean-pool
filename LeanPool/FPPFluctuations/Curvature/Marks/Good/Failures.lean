/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Measurable

/-! Measurable counts of sites with too many failed radius tests. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

open Classical in
theorem good_measurable_filter_card {Ω ι : Type*} [MeasurableSpace Ω] (S : Finset ι)
    (test : ι → Ω → Prop) (h : ∀ i ∈ S, MeasurableSet {ω | test i ω}) :
    Measurable (fun ω => ((S.filter (fun i => test i ω)).card : ℝ≥0∞)) := by
  simp only [Finset.card_filter, Nat.cast_sum]
  refine Finset.measurable_sum S (fun i hi => ?_)
  have he : (fun ω => ((if test i ω then 1 else 0 : ℕ) : ℝ≥0∞)) =
      (fun ω => if test i ω then (1 : ℝ≥0∞) else 0) := by
    funext ω
    split <;> simp
  rw [he]
  exact Measurable.ite (h i hi) measurable_const measurable_const

open Classical in
theorem good_measurableSet_encounter_mem (μ : PtNorm 1) (t : ℝ) (n L m : ℕ)
    (pr : LayerProblem) (A R : ℝ) (o : ℤ × ℤ) :
    MeasurableSet {ω | o ∈ encounterSet μ t n L 0 m (problemInitPrice μ t pr)
        (problemFinalPrice μ t pr) A R ω} := by
  unfold encounterSet
  simp only [Finset.mem_filter]
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter (measurableSet_isEncounter ..))))

open Classical in
theorem good_measurableSet_many_failed (μ : PtNorm 1) (t : ℝ) (L m : ℕ)
    (pr : LayerProblem) (T : Finset ℕ) (σ D₀ τ δ : ℝ) (T₀ : ℕ) (o : Vertex 1) :
    MeasurableSet {ω | δ * (T.card : ℝ) <
      ((T.filter fun j => ¬ RadiusPasses μ t L 0 m (problemInitPrice μ t pr) (problemFinalPrice μ t
        pr)
        σ D₀ τ T₀ (2 ^ j) o ω).card : ℝ)} := by
  have hm := good_measurable_filter_card T
    (fun j ω => ¬ RadiusPasses μ t L 0 m (problemInitPrice μ t pr)
      (problemFinalPrice μ t pr) σ D₀ τ T₀ (2 ^ j) o ω)
    (fun _ _ => (measurableSet_radiusPasses ..).compl)
  have he := hm.ennreal_toReal
  simp only [ENNReal.toReal_natCast] at he
  apply measurableSet_lt (measurable_const (a := δ * (T.card : ℝ)))
  convert he using 2
  congr 1
  apply congrArg Finset.card
  ext j
  simp only [Finset.mem_filter]

open Classical in
theorem good_enough_passes {ι : Type*} (T : Finset ι) (p : ι → Prop) (δ : ℝ)
    (h : ¬ δ * (T.card : ℝ) < ((T.filter fun j => ¬ p j).card : ℝ)) :
    (1 - δ) * (T.card : ℝ) ≤ ((T.filter p).card : ℝ) := by
  have he := Finset.card_filter_add_card_filter_not (s := T) p
  have he' : ((T.filter p).card : ℝ) + ((T.filter fun j => ¬ p j).card : ℝ) = T.card := by
    exact_mod_cast he
  linarith only [he', le_of_not_gt h]

end FPPCurvature
