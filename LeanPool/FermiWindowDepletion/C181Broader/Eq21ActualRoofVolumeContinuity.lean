/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq21ActualRoofInteriorStability
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Eq21 Actual Roof Volume Continuity -/

public section
noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology

namespace C181Broader


/-- True Lebesgue volume passes to the native Hausdorff limit inside a
common compact cylinder. Convexity gives convergence of indicators at
interior points; the entire exceptional frontier has Haar measure zero.
In particular lower-dimensional limiting roofs are handled honestly. -/
theorem eq21_actual_roof_volume_hausdorff_tendsto {d : ℕ}
    (K : ℕ → NonemptyCompacts (((Fin d → ℝ) × ℝ))) (L : NonemptyCompacts (((Fin d → ℝ) × ℝ)))
    (D : Set (((Fin d → ℝ) × ℝ))) (hD : IsCompact D)
    (hK : Tendsto K atTop (𝓝 L)) (hc : ∀ n, Convex ℝ (K n : Set (((Fin d → ℝ) × ℝ))))
    (hB : ∀ n, (K n : Set (((Fin d → ℝ) × ℝ))) ⊆ D) :
    Tendsto (fun n => volume.real (K n : Set (((Fin d → ℝ) × ℝ)))) atTop
      (𝓝 (volume.real (L : Set (((Fin d → ℝ) × ℝ))))) := by
  let : (volume : Measure ((Fin d → ℝ) × ℝ)).IsAddHaarMeasure :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin d → ℝ)) (volume :
      Measure ℝ)
  let F (n : ℕ) := (K n : Set (((Fin d → ℝ) × ℝ))).indicator (fun _ => (1 : ℝ))
  let G := (L : Set (((Fin d → ℝ) × ℝ))).indicator (fun _ => (1 : ℝ))
  let B := D.indicator (fun _ => (1 : ℝ))
  have hcL := eq21_actual_hausdorff_convex_limit K L hK hc
  have hμ : volume (frontier (L : Set (((Fin d → ℝ) × ℝ)))) = 0 := hcL.addHaar_frontier volume
  have hAE : ∀ᵐ x : ((Fin d → ℝ) × ℝ) ∂volume, x ∉ frontier (L : Set (((Fin d → ℝ) × ℝ))) :=
    measure_eq_zero_iff_ae_notMem.mp hμ
  have hConv : ∀ᵐ x : ((Fin d → ℝ) × ℝ) ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (G x)) := by
    filter_upwards [hAE] with x hx
    by_cases hL : x ∈ (L : Set (((Fin d → ℝ) × ℝ)))
    · have hi : x ∈ interior (L : Set (((Fin d → ℝ) × ℝ))) := by
        by_contra hnot
        exact hx ⟨subset_closure hL, hnot⟩
      have hEv := eq21_actual_interior_eventually_mem K L hK hc x hi
      have hEq : (fun n => (1 : ℝ)) =ᶠ[atTop] (fun n => F n x) := hEv.mono
        (fun n hn => (indicator_of_mem hn (fun _ => (1 : ℝ))).symm)
      rw [show G x = (1 : ℝ) from indicator_of_mem hL _]
      exact tendsto_const_nhds.congr' hEq
    · have hEv := eq21_actual_exterior_eventually_not_mem K L hK x hL
      have hEq : (fun n => (0 : ℝ)) =ᶠ[atTop] (fun n => F n x) := hEv.mono
        (fun n hn => (indicator_of_notMem hn (fun _ => (1 : ℝ))).symm)
      rw [show G x = (0 : ℝ) from indicator_of_notMem hL _]
      exact tendsto_const_nhds.congr' hEq
  have hFm (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    (measurable_const.indicator (K n).isCompact.measurableSet).aestronglyMeasurable
  have hBi : Integrable B volume := (integrable_indicator_iff hD.measurableSet).2
    (integrableOn_const hD.measure_lt_top.ne)
  have hDom (n : ℕ) : ∀ᵐ x ∂volume, ‖F n x‖ ≤ B x := by
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ (K n : Set (((Fin d → ℝ) × ℝ)))
    · rw [show F n x = (1 : ℝ) from indicator_of_mem hx _,
        show B x = (1 : ℝ) from indicator_of_mem (hB n hx) _, norm_one]
    · rw [show F n x = (0 : ℝ) from indicator_of_notMem hx _, norm_zero]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  have hT := tendsto_integral_of_dominated_convergence B hFm hBi hDom hConv
  have hFI (n : ℕ) : (∫ x, F n x) = volume.real (K n : Set (((Fin d → ℝ) × ℝ))) :=
    integral_indicator_one (K n).isCompact.measurableSet
  have hGI : (∫ x, G x) = volume.real (L : Set (((Fin d → ℝ) × ℝ))) :=
    integral_indicator_one L.isCompact.measurableSet
  simp_rw [hFI, hGI] at hT
  exact hT

/-- A positive-volume convex limiting roof is full-dimensional in the
precise sense that it has nonempty ambient interior. -/
theorem eq21_actual_positive_volume_roof_interior {d : ℕ}
    (K : Set (((Fin d → ℝ) × ℝ))) (hK : Convex ℝ K) (hV : 0 < volume.real K) :
    (interior K).Nonempty := by
  let : (volume : Measure ((Fin d → ℝ) × ℝ)).IsAddHaarMeasure :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin d → ℝ)) (volume :
      Measure ℝ)
  by_contra hn
  have hz : interior K = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
  have hs := measure_interior_of_null_frontier (hK.addHaar_frontier volume)
  rw [hz, measure_empty] at hs
  rw [measureReal_def, ← hs, ENNReal.toReal_zero] at hV
  exact (lt_irrefl _) hV

end C181Broader
