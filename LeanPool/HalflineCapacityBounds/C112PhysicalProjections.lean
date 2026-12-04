/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import LeanPool.HalflineCapacityBounds.C112VenueModel

/-! Physical endpoint projections in the dimensionless full-line momentum
representation. Mathlib's inverse Fourier coordinate is q/(2π), so the
position half-line is selected by its unchanged sign. -/

@[expose] public section

noncomputable section

namespace C112

open MeasureTheory Set Filter
open scoped ComplexConjugate


theorem momentumMultiplier_apply_ae (m : ℝ → ℂ) (hm : AEStronglyMeasurable m volume)
    (hbound : ∀ u, ‖m u‖ ≤ 1) (f : FullLine) :
    (fun u => momentumMultiplier m hm hbound f u) =ᵐ[volume] fun u => m u * f u :=
  (multiplier_memLp m hm hbound f).coeFn_toLp


theorem lineCut_apply_ae (s : Set ℝ) (hs : MeasurableSet s) (f : FullLine) :
    (fun u => lineCut s hs f u) =ᵐ[volume] s.indicator (fun u => f u) := by
  refine (momentumMultiplier_apply_ae _ _ _ f).mono fun u hu => hu.trans ?_
  by_cases h : u ∈ s <;> simp [h]

theorem lineCut_selfAdjoint (s : Set ℝ) (hs : MeasurableSet s) :
    IsSelfAdjoint (lineCut s hs) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lineCut_apply_ae s hs f, lineCut_apply_ae s hs g] with u hf hg
  change inner ℂ (lineCut s hs f u) (g u) = inner ℂ (f u) (lineCut s hs g u)
  rw [hf, hg]
  by_cases h : u ∈ s <;> simp [h]

theorem lineCut_idempotent (s : Set ℝ) (hs : MeasurableSet s) :
    lineCut s hs * lineCut s hs = lineCut s hs := by
  ext f : 1
  apply Lp.ext
  filter_upwards [lineCut_apply_ae s hs (lineCut s hs f), lineCut_apply_ae s hs f]
    with u hff hf
  change lineCut s hs (lineCut s hs f) u = lineCut s hs f u
  rw [hff]
  by_cases h : u ∈ s
  · simp [h, hf]
  · simp [h, hf]


theorem freePhase_conj (τ u : ℝ) : conj (freePhase τ u) = freePhase (-τ) u := by
  rw [freePhase, freePhase, ← Complex.exp_conj]
  push_cast
  simp


theorem freePropagation_apply_ae (τ : ℝ) (f : FullLine) :
    (fun u => freePropagation τ f u) =ᵐ[volume] fun u => freePhase τ u * f u :=
  momentumMultiplier_apply_ae _ _ _ f

theorem freePropagation_norm (τ : ℝ) (f : FullLine) :
    ‖freePropagation τ f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [freePropagation_apply_ae τ f] with u hu
  rw [hu, norm_mul, freePhase_norm, one_mul]

theorem freePropagation_mul_inverse (τ : ℝ) :
    freePropagation τ * freePropagation (-τ) = 1 := by
  ext f : 1
  apply Lp.ext
  filter_upwards [freePropagation_apply_ae τ (freePropagation (-τ) f),
    freePropagation_apply_ae (-τ) f] with u h₁ h₂
  change freePropagation τ (freePropagation (-τ) f) u = f u
  rw [h₁, h₂, ← mul_assoc]
  have h : freePhase τ u * freePhase (-τ) u = 1 := by
    rw [freePhase, freePhase, ← Complex.exp_add]
    push_cast
    simp
  rw [h, one_mul]

/-- A unitary free evolution obtained from its literal momentum-space phase. -/
def freeEvolution (τ : ℝ) : FullLine ≃ₗᵢ[ℂ] FullLine where
  toLinearEquiv :=
    { (freePropagation τ).toLinearMap with
      invFun := freePropagation (-τ)
      left_inv := fun f => by
        have h : freePropagation (-τ) * freePropagation τ = 1 := by
          simpa only [neg_neg] using freePropagation_mul_inverse (-τ)
        exact DFunLike.congr_fun h f
      right_inv := fun f => DFunLike.congr_fun (freePropagation_mul_inverse τ) f }
  norm_map' := freePropagation_norm τ


theorem positionAt_eq_isometry (τ : ℝ) :
    positionAt τ = ((freeEvolution τ).trans (Lp.fourierTransformₗᵢ ℝ ℂ).symm :
      FullLine →L[ℂ] FullLine) := rfl

theorem leftProjectionAt_selfAdjoint (τ : ℝ) : IsSelfAdjoint (leftProjectionAt τ) := by
  have hcut := (lineCut_selfAdjoint (Iio (0 : ℝ)) measurableSet_Iio).adjoint_eq
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
  simp only [leftProjectionAt, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
    hcut, ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

theorem leftProjectionAt_idempotent (τ : ℝ) :
    leftProjectionAt τ * leftProjectionAt τ = leftProjectionAt τ := by
  let V := (freeEvolution τ).trans (Lp.fourierTransformₗᵢ ℝ ℂ).symm
  have hunit : (V : FullLine →L[ℂ] FullLine) * (V : FullLine →L[ℂ] FullLine).adjoint = 1 := by
    rw [V.adjoint_eq_symm]
    ext f : 1
    exact V.apply_symm_apply f
  let P := lineCut (Iio (0 : ℝ)) measurableSet_Iio
  change ((positionAt τ).adjoint * P * positionAt τ) *
    ((positionAt τ).adjoint * P * positionAt τ) = (positionAt τ).adjoint * P * positionAt τ
  rw [positionAt_eq_isometry]
  change ((V : FullLine →L[ℂ] FullLine).adjoint * P * (V : FullLine →L[ℂ] FullLine)) *
    ((V : FullLine →L[ℂ] FullLine).adjoint * P * (V : FullLine →L[ℂ] FullLine)) = _
  calc
    _ = (V : FullLine →L[ℂ] FullLine).adjoint * P *
        ((V : FullLine →L[ℂ] FullLine) * (V : FullLine →L[ℂ] FullLine).adjoint) *
        P * (V : FullLine →L[ℂ] FullLine) := by simp only [mul_assoc]
    _ = _ := by
      rw [hunit, mul_one, mul_assoc _ P P, lineCut_idempotent]


/-- The positive-momentum projection is the cut in the original u coordinate. -/
def positiveMomentum : FullLine →L[ℂ] FullLine :=
  lineCut (Ioi (0 : ℝ)) measurableSet_Ioi

theorem positiveMomentum_add_negativeMomentum :
    positiveMomentum + lineCut (Iio (0 : ℝ)) measurableSet_Iio = 1 := by
  ext f : 1
  apply Lp.ext
  filter_upwards [volume.ae_ne (0 : ℝ),
    lineCut_apply_ae (Ioi (0 : ℝ)) measurableSet_Ioi f,
    lineCut_apply_ae (Iio (0 : ℝ)) measurableSet_Iio f,
    Lp.coeFn_add (positiveMomentum f) (lineCut (Iio (0 : ℝ)) measurableSet_Iio f)]
    with u hu hp hn hadd
  change (positiveMomentum f + lineCut (Iio (0 : ℝ)) measurableSet_Iio f) u = f u
  rw [hadd]
  change positiveMomentum f u + lineCut (Iio (0 : ℝ)) measurableSet_Iio f u = f u
  rw [positiveMomentum, hp, hn]
  rcases lt_or_gt_of_ne hu with h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h, not_lt.mpr h.le]

/-- The three actual physical cuts sum to the corrected observable plus two
identities. The first cut is the original positive-momentum projection. -/
theorem correctedBackflow_eq_sum_physical_cuts :
    correctedBackflow = positiveMomentum + leftProjectionAt 1 + (1 - leftProjectionAt (-1)) -
      2 • (1 : FullLine →L[ℂ] FullLine) := by
  unfold correctedBackflow
  have h : lineCut (Iio (0 : ℝ)) measurableSet_Iio = 1 - positiveMomentum :=
    eq_sub_of_add_eq (add_comm _ _ |>.trans positiveMomentum_add_negativeMomentum)
  rw [h]
  abel

/-- Equation (2) on the full space, with zero action outside positive momentum. -/
def ordinaryBackflowOnLine : FullLine →L[ℂ] FullLine :=
  positiveMomentum * (leftProjectionAt 1 - leftProjectionAt (-1)) * positiveMomentum

theorem positiveMomentum_mul_negativeMomentum :
    positiveMomentum * lineCut (Iio (0 : ℝ)) measurableSet_Iio = 0 := by
  ext f : 1
  apply Lp.ext
  filter_upwards [lineCut_apply_ae (Ioi (0 : ℝ)) measurableSet_Ioi
      (lineCut (Iio (0 : ℝ)) measurableSet_Iio f),
    lineCut_apply_ae (Iio (0 : ℝ)) measurableSet_Iio f,
    Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ))] with u hp hn hz
  change lineCut (Ioi (0 : ℝ)) measurableSet_Ioi (lineCut (Iio (0 : ℝ)) measurableSet_Iio f) u =
    (0 : FullLine) u
  rw [hp, Pi.zero_apply] at *
  by_cases h : 0 < u
  · simp [h, not_lt.mpr h.le, hn]
  · simp [h]

/-- The actual positive-momentum cut compresses the corrected observable
to the ordinary observable, because its negative-population term vanishes. -/
theorem ordinaryBackflowOnLine_eq_corrected_compression :
    ordinaryBackflowOnLine = positiveMomentum * correctedBackflow * positiveMomentum := by
  unfold ordinaryBackflowOnLine correctedBackflow
  rw [mul_sub (a := positiveMomentum) (b := leftProjectionAt 1 - leftProjectionAt (-1)),
    positiveMomentum_mul_negativeMomentum, sub_zero]

end C112

end

end
