/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112PhysicalBandKernel
public import LeanPool.HalflineCapacityBounds.C112VenueModel

/-! The same bounded band embeds in the full and positive-momentum spaces. -/

@[expose] public section

noncomputable section

namespace C112

open MeasureTheory Set Filter
open scoped ENNReal

theorem restrict_measure_le (s : Set ℝ) :
    volume.restrict s ≤ (1 : ℝ≥0∞) • (volume : Measure ℝ) := by
  simpa only [one_smul] using (Measure.restrict_le_self : volume.restrict s ≤ volume)

/-- An orbital restricted to a measurable region keeps its literal representative. -/
def restrictRegion (s : Set ℝ) (f : FullLine) : LineRegion s :=
  Lp.LpToLpOfMeasureLeSMul (by simp : (1 : ℝ≥0∞) ≠ ∞) (restrict_measure_le s) f

theorem restrictRegion_apply_ae (s : Set ℝ) (f : FullLine) :
    (fun u => restrictRegion s f u) =ᵐ[volume.restrict s] fun u => f u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _

theorem extendRegion_restrictRegion (s : Set ℝ) (hs : MeasurableSet s) (f : FullLine) :
    extendRegion s hs (restrictRegion s f) = lineCut s hs f := by
  apply Lp.ext
  have h := (ae_restrict_iff' hs).mp (restrictRegion_apply_ae s f)
  filter_upwards [h, extendRegion_apply_ae s hs (restrictRegion s f), lineCut_apply_ae s hs f]
    with u hr he hc
  rw [he, hc]
  by_cases hu : u ∈ s
  · simpa only [indicator_of_mem hu] using hr hu
  · simp [hu]

theorem positiveMomentumInclusion_adjoint_comp_self :
    positiveMomentumInclusion.adjoint ∘L positiveMomentumInclusion = 1 :=
  (ContinuousLinearMap.norm_map_iff_adjoint_comp_self positiveMomentumInclusion).mp
    (extendRegion _ measurableSet_Ioi).norm_map


theorem positiveMomentumInclusion_comp_bandInclusion {a b : ℝ} (ha : 0 ≤ a) :
    positiveMomentumInclusion ∘L bandInclusion a b =
      (extendRegion (Ioo a b) measurableSet_Ioo).toContinuousLinearMap := by
  ext f : 1
  let g := extendRegion (Ioo a b) measurableSet_Ioo f
  let h := restrictRegion (Ioi (0 : ℝ)) g
  have hg : lineCut (Ioi (0 : ℝ)) measurableSet_Ioi g = g := by
    apply Lp.ext
    filter_upwards [lineCut_apply_ae (Ioi (0 : ℝ)) measurableSet_Ioi g,
      extendRegion_apply_ae (Ioo a b) measurableSet_Ioo f] with u hp hband
    rw [hp]
    by_cases hu : 0 < u
    · simp [hu]
    · have hu' : u ∉ Ioo a b := fun hh => hu (ha.trans_lt hh.1)
      change g u = _ at hband
      simp [hu, hband, hu']
  have hh : positiveMomentumInclusion h = g := by
    exact (extendRegion_restrictRegion _ measurableSet_Ioi g).trans hg
  change positiveMomentumInclusion (positiveMomentumInclusion.adjoint g) = g
  have hleft := DFunLike.congr_fun positiveMomentumInclusion_adjoint_comp_self h
  have hright : positiveMomentumInclusion.adjoint (positiveMomentumInclusion h) = h := hleft
  exact (congrArg positiveMomentumInclusion (hh ▸ hright)).trans hh

private theorem nested_compression
    {H K L : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (i : K →L[ℂ] H) (e : L →L[ℂ] K) (D : H →L[ℂ] H) :
    e.adjoint ∘L (i.adjoint ∘L D ∘L i) ∘L e =
      (i ∘L e).adjoint ∘L D ∘L (i ∘L e) := by
  rw [ContinuousLinearMap.adjoint_comp]
  simp only [ContinuousLinearMap.comp_assoc]

theorem ordinary_band_compression_eq_bandBackflow {a b : ℝ} (ha : 0 ≤ a) :
    (bandInclusion a b).adjoint ∘L ordinaryBackflow ∘L bandInclusion a b =
      bandBackflow a b := by
  have h := physical_band_compression_eq_bandBackflow (b := b) ha
  dsimp only at h
  rw [ordinaryBackflow_eq_corrected_compression, nested_compression,
    positiveMomentumInclusion_comp_bandInclusion ha]
  exact h

end C112

end

end
