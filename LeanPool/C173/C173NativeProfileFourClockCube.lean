/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileFourRowClock
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Original unnormalized force clock pushforward to the real cube -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal
namespace C173.Call47

open Pathwise Call40

/-- The closed real four-clock cube of the original physical horizon. -/
def nativeProfileFourClockCube (H : ℝ≥0) : Set (Fin 4 → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Icc 0 (H : ℝ)

/-- Exact original unnormalized force-clock pushforward. Its four
coordinate subtype inclusions produce ordinary Lebesgue restricted
to the physical cube, with no compensating factors. -/
theorem nativeProfile_four_force_clock_map_cube (H : ℝ≥0) :
    (tupleTimeMeasure H (fun _ : Fin 4 ↦ VertexKind.force)).map
      (fun t : Fin 4 → Horizon (H : ℝ) ↦ fun i ↦ (t i : ℝ)) =
        (volume : Measure (Fin 4 → ℝ)).restrict (nativeProfileFourClockCube H) := by
  let μ := (volume : Measure ℝ).comap (Subtype.val : Horizon (H : ℝ) → ℝ)
  let ν := (volume : Measure ℝ).restrict (Set.Icc 0 (H : ℝ))
  have hOne : MeasurePreserving (Subtype.val : Horizon (H : ℝ) → ℝ) μ ν :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe measurableSet_Icc (volume : Measure ℝ)⟩
  have hPi : MeasurePreserving (fun t : Fin 4 → Horizon (H : ℝ) ↦ fun i ↦ (t i : ℝ))
      (Measure.pi fun _ : Fin 4 ↦ μ) (Measure.pi fun _ : Fin 4 ↦ ν) :=
    measurePreserving_pi _ (fun _ : Fin 4 ↦ ν) (fun _ ↦ hOne)
  change (Measure.pi fun _ : Fin 4 ↦ μ).map _ = _
  rw [hPi.map_eq]
  exact (Measure.restrict_pi_pi (fun _ : Fin 4 ↦ (volume : Measure ℝ)) (fun _ ↦ Set.Icc 0 (H
    : ℝ))).symm

/-- A function with physical cube support integrates identically
over the original four bulk clocks and all real times. -/
theorem nativeProfile_four_force_clock_integral_real (H : ℝ≥0)
    (F : (Fin 4 → ℝ) → ℝ) (hF : Measurable F)
    (hs : ∀ x ∉ nativeProfileFourClockCube H, F x = 0) :
    (∫ t : Fin 4 → Horizon (H : ℝ), F (fun i ↦ (t i : ℝ))
      ∂tupleTimeMeasure H (fun _ : Fin 4 ↦ .force)) = ∫ x : Fin 4 → ℝ, F x := by
  classical
  have hM : Measurable (fun t : Fin 4 → Horizon (H : ℝ) ↦ fun i ↦ (t i : ℝ)) :=
    Measurable.of_eval (fun i ↦
      (measurable_subtype_coe : Measurable (Subtype.val : Horizon (H : ℝ) → ℝ)).comp
        (measurable_pi_apply i))
  rw [← integral_map hM.aemeasurable hF.aestronglyMeasurable,
    nativeProfile_four_force_clock_map_cube]
  have hc : MeasurableSet (nativeProfileFourClockCube H) :=
    MeasurableSet.univ_pi (fun _ : Fin 4 ↦ measurableSet_Icc)
  rw [← integral_indicator hc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ nativeProfileFourClockCube H
  · exact indicator_of_mem hx F
  · rw [indicator_of_notMem hx, hs x hx]

/-- The full real physical clock integral is unchanged by any genuine
coordinate reorder. This uses the actual product Lebesgue measure. -/
theorem nativeProfile_four_real_clock_permutation (σ : Equiv.Perm (Fin 4)) (F : (Fin 4 → ℝ) → ℝ) :
    (∫ t : Fin 4 → ℝ, F (t ∘ σ)) = ∫ t : Fin 4 → ℝ, F t := by
  have h (t : Fin 4 → ℝ) : (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 ↦ ℝ) σ.symm) t = t ∘ σ := by
    funext i
    simpa only [Equiv.symm_apply_apply, Function.comp_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 4 ↦ ℝ) σ.symm t (σ i))
  simpa only [h] using (volume_measurePreserving_piCongrLeft (fun _ : Fin 4 ↦ ℝ)
    σ.symm).integral_comp' F

end C173.Call47
