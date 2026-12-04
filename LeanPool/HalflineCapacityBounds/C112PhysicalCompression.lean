/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112PhysicalProjections
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import LeanPool.HalflineCapacityBounds.C112VenueModel

/-! Literal zero extension gives the physical Hilbert-space compression, with
the same orbital convention as the C112 domain and feasibility proof. -/

@[expose] public section

noncomputable section

namespace C112

open MeasureTheory Set Filter


theorem extendRegion_apply_ae (s : Set ℝ) (hs : MeasurableSet s) (f : LineRegion s) :
    (fun u => extendRegion s hs f u) =ᵐ[volume] s.indicator (fun u => f u) :=
  (extendRegion_memLp s hs f).coeFn_toLp

theorem lineCut_extendRegion (s : Set ℝ) (hs : MeasurableSet s) (f : LineRegion s) :
    lineCut s hs (extendRegion s hs f) = extendRegion s hs f := by
  apply Lp.ext
  filter_upwards [lineCut_apply_ae s hs (extendRegion s hs f),
    extendRegion_apply_ae s hs f] with u hcut hext
  rw [hcut]
  by_cases hu : u ∈ s
  · simp [hu]
  · simp [hu, hext]


theorem negativeMomentum_cut_positiveMomentumInclusion :
    lineCut (Iio (0 : ℝ)) measurableSet_Iio ∘L positiveMomentumInclusion = 0 := by
  ext f : 1
  apply Lp.ext
  filter_upwards [lineCut_apply_ae (Iio (0 : ℝ)) measurableSet_Iio
    (positiveMomentumInclusion f), extendRegion_apply_ae (Ioi (0 : ℝ)) measurableSet_Ioi f,
    Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ))]
    with u hcut hext hzero
  change lineCut (Iio (0 : ℝ)) measurableSet_Iio (positiveMomentumInclusion f) u = (0 : FullLine) u
  rw [hcut, hzero]
  change _ = (0 : ℂ)
  change positiveMomentumInclusion f u = (Ioi (0 : ℝ)).indicator (fun u => f u) u at hext
  by_cases hu : u < 0
  · simp [hu, hext, not_lt.mpr hu.le]
  · simp [hu]

/-- The actual ordinary half-line observable is the isometric compression of
the corrected full-line observable, as used in Appendix A.1. -/
theorem ordinaryBackflow_eq_corrected_compression :
    ordinaryBackflow =
      positiveMomentumInclusion.adjoint ∘L correctedBackflow ∘L positiveMomentumInclusion := by
  unfold ordinaryBackflow correctedBackflow
  simp only [ContinuousLinearMap.sub_comp, negativeMomentum_cut_positiveMomentumInclusion,
    sub_zero]

theorem correctedBackflow_selfAdjoint : IsSelfAdjoint correctedBackflow := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  let P₁ := leftProjectionAt 1
  let P₂ := leftProjectionAt (-1)
  let cut := lineCut (Iio (0 : ℝ)) measurableSet_Iio
  have h₁ : inner ℂ (P₁ f) g = inner ℂ f (P₁ g) :=
    (leftProjectionAt_selfAdjoint 1).isSymmetric f g
  have h₂ : inner ℂ (P₂ f) g = inner ℂ f (P₂ g) :=
    (leftProjectionAt_selfAdjoint (-1)).isSymmetric f g
  have h₃ : inner ℂ (cut f) g = inner ℂ f (cut g) :=
    (lineCut_selfAdjoint (Iio (0 : ℝ)) measurableSet_Iio).isSymmetric f g
  change inner ℂ (P₁ f - P₂ f - cut f) g = inner ℂ f (P₁ g - P₂ g - cut g)
  simp only [inner_sub_left, inner_sub_right]
  rw [h₁, h₂, h₃]

theorem ordinaryBackflow_selfAdjoint : IsSelfAdjoint ordinaryBackflow := by
  rw [ordinaryBackflow_eq_corrected_compression, ContinuousLinearMap.isSelfAdjoint_iff']
  simp [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
    correctedBackflow_selfAdjoint.adjoint_eq]

end C112

end

end
