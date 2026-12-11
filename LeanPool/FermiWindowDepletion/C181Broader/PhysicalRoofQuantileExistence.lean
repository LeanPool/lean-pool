/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith

/-! # Physical Roof Quantile Existence -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace C181Broader

private theorem actual_roof_haar (d : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure ((Fin d → ℝ) × ℝ)) := by
  change Measure.IsAddHaarMeasure ((volume : Measure (Fin d → ℝ)).prod (volume : Measure ℝ))
  let : Measure.IsAddHaarMeasure (volume : Measure (Fin d → ℝ)) := isAddHaarMeasure_volume_pi
    (Fin d)
  exact Measure.prod.instIsAddHaarMeasure _ _

/-- The volume of the roof portion below a threshold for the given linear projection. -/
@[expose] def roofCutMass {d : ℕ} (K : Set ((Fin d → ℝ) × ℝ))
    (u : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ) (t : ℝ) : ℝ := (volume.restrict K).real (u ⁻¹' Iic t)

private theorem roof_projection_atom_free {d : ℕ}
    (u : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ) (onto : Function.Surjective u) (t : ℝ) :
    (volume : Measure ((Fin d → ℝ) × ℝ)) (u ⁻¹' {t}) = 0 := by
  let := actual_roof_haar d
  let N := ({t} : AffineSubspace ℝ ℝ).comap u.toLinearMap.toAffineMap
  have notfull : N ≠ ⊤ := by
    intro eq
    obtain ⟨x, hx⟩ := onto (t + 1)
    have m : x ∈ N := by simp only [eq, AffineSubspace.mem_top]
    change u x = t at m
    linarith only [m, hx]
  exact Measure.addHaar_affineSubspace volume N notfull

/-- Every compact roof has an atom-free continuous cumulative section-volume
law along every onto linear probe; no positive slice-density or quantile
regularity is assumed. -/
theorem roofCutMass_continuous {d : ℕ} (K : Set ((Fin d → ℝ) × ℝ)) (kc : IsCompact K)
    (u : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ) (onto : Function.Surjective u) :
    Continuous (roofCutMass K u) := by
  classical
  let μ : Measure ((Fin d → ℝ) × ℝ) := volume.restrict K
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr kc.measure_ne_top
  let H (t : ℝ) := u ⁻¹' Iic t
  let Y (t : ℝ) := (H t).indicator (1 : ((Fin d → ℝ) × ℝ) → ℝ)
  have hm (t : ℝ) : MeasurableSet (H t) := u.continuous.measurable measurableSet_Iic
  have rep (t : ℝ) : (∫ x, Y t x ∂μ) = roofCutMass K u t := integral_indicator_one (hm t)
  rw [continuous_iff_continuousAt]
  intro t
  have off : ∀ᵐ x ∂(volume : Measure ((Fin d → ℝ) × ℝ)), u x ≠ t := by
    rw [ae_iff]
    simpa only [not_not, Set.preimage, mem_singleton_iff] using roof_projection_atom_free u onto t
  have away := off.filter_mono (ae_mono (Measure.restrict_le_self : μ ≤ volume))
  have dct : Tendsto (fun s => ∫ x, Y s x ∂μ) (𝓝 t) (𝓝 (∫ x, Y t x ∂μ)) := by
    apply tendsto_integral_filter_of_norm_le_const
    · exact .of_forall fun s => (measurable_one.indicator (hm s)).aestronglyMeasurable
    · refine ⟨1, .of_forall fun s => .of_forall fun x => ?_⟩
      by_cases hx : x ∈ H s <;> simp [Y, hx]
    · filter_upwards [away] with x h
      apply tendsto_const_nhds.congr'
      rcases lt_or_gt_of_ne h with lt|gt
      · filter_upwards [lt_mem_nhds lt] with y hy
        have ht : x ∈ H t := lt.le
        have hx : x ∈ H y := hy.le
        simp only [Y, Set.indicator_of_mem, ht, hx]
      · filter_upwards [gt_mem_nhds gt] with y hy
        have ht : x ∉ H t := not_le_of_gt gt
        have hx : x ∉ H y := not_le_of_gt hy
        exact (Set.indicator_of_notMem ht _).trans (Set.indicator_of_notMem hx _).symm
  change Tendsto (roofCutMass K u) (𝓝 t) (𝓝 (roofCutMass K u t))
  simpa only [rep] using dct

/-- For each desired probability mass of a compact body an actual closed
halfspace realizes it. The theorem chooses no auxiliary plane or free cuts. -/
theorem roofCutMass_attains {d : ℕ} (K : Set ((Fin d → ℝ) × ℝ)) (kc : IsCompact K) (kn :
  K.Nonempty)
    (u : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ) (onto : Function.Surjective u) (v : ℝ)
    (hv : v ∈ Icc (0 : ℝ) (volume.real K)) : ∃ t : ℝ, roofCutMass K u t = v := by
  obtain ⟨a, ha, lo⟩ := kc.exists_isMinOn kn u.continuous.continuousOn
  obtain ⟨b, _, hi⟩ := kc.exists_isMaxOn kn u.continuous.continuousOn
  have zero : roofCutMass K u (u a-1) = 0 := by
    rw [roofCutMass, measureReal_restrict_apply (u.continuous.measurable measurableSet_Iic)]
    have z : (u ⁻¹' Iic (u a-1)) ∩ K = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro x h
      have h1 : u a ≤ u x := lo h.2
      have h2 : u x ≤ u a-1 := h.1
      linarith only [h1, h2])
    simp only [z, measureReal_empty]
  have max : roofCutMass K u (u b) = volume.real K := by
    have bound : K ⊆ u ⁻¹' Iic (u b) := fun _ hx => hi hx
    rw [roofCutMass, measureReal_restrict_apply (u.continuous.measurable
      measurableSet_Iic), inter_eq_right.mpr bound]
  have ab : u a-1 ≤ u b := (sub_le_self _ zero_le_one).trans (show u a ≤ u b from hi ha)
  obtain ⟨t, _, hit⟩ := intermediate_value_Icc ab (roofCutMass_continuous K kc u onto).continuousOn
    (show v ∈ Icc (roofCutMass K u (u a-1)) (roofCutMass K u (u b)) by rw [zero, max]; exact hv)
  exact ⟨t, hit⟩

end C181Broader
