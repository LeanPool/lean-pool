/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Compact averages of rank-one operators over orbits -/

@[expose] public section
namespace FourierBank
noncomputable section
namespace FourierCompactRankAverage
open MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ComplexConjugate
variable {G E : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]

/-- The operator average `∫ rankOne (v x) (v x) ∂μ` of the rank-one operators along `v`. -/
def average (v : G → E) : E →L[ℂ] E := ∫ x, rankOne ℂ (v x) (v x) ∂μ

omit [Group G] [MeasurableMul G] [CompleteSpace E] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
theorem orbit_integrable {v : G → E} (hv : Continuous v) :
    Integrable (fun x => rankOne ℂ (v x) (v x)) μ := by
  have hc : Continuous (fun x => rankOne ℂ (v x) (v x)) :=
    by
      simp only [rankOne_def]
      exact isBoundedBilinearMap_smulRight.continuous.comp
          (((innerSL ℂ).continuous.comp hv).prodMk hv)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [CompleteSpace E] in
theorem rank_one_compact (x : E) : IsCompactOperator (rankOne ℂ x x) := by
  rw [rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ x)).clm_comp (toSpanSingleton ℂ x)

omit [Group G] [MeasurableMul G] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
theorem average_compact {v : G → E} (hv : Continuous v) : IsCompactOperator (average μ v) := by
  let K := compactOperator (RingHom.id ℂ) E E
  have hconv : Convex ℝ (K : Set (E →L[ℂ] E)) := (K.restrictScalars ℝ).convex
  have hclosed : IsClosed (K : Set (E →L[ℂ] E)) := isClosed_setOfPred_isCompactOperator
  exact hconv.integral_mem hclosed (Filter.Eventually.of_forall fun x => rank_one_compact (v x))
      (orbit_integrable μ hv)

omit [Group G] [MeasurableMul G] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
theorem average_inner {v : G → E} (hv : Continuous v) (y z : E) :
    inner ℂ y (average μ v z) = ∫ x, inner ℂ y (rankOne ℂ (v x) (v x) z) ∂μ := by
  rw [average,integral_apply (orbit_integrable μ hv)]
  exact ((innerSL ℂ y).integral_comp_comm
      ((ContinuousLinearMap.apply ℂ E z).integrable_comp (orbit_integrable μ hv))).symm

omit [Group G] [MeasurableMul G] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
theorem average_symm {v : G → E} (hv : Continuous v) : (average μ v).IsSymmetric := by
  intro y z
  change inner ℂ (average μ v y) z = inner ℂ y (average μ v z)
  rw [← inner_conj_symm (average μ v y) z, average_inner μ hv, ← integral_conj, average_inner μ hv]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [inner_conj_symm]
  exact isSymmetric_rankOne_self (v x) y z

omit [Group G] [MeasurableMul G] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
theorem average_quadratic {v : G → E} (hv : Continuous v) (z : E) :
    Complex.re (inner ℂ z (average μ v z)) = ∫ x, ‖inner ℂ (v x) z‖ ^ 2 ∂μ := by
  change RCLike.re (inner ℂ z (average μ v z)) = _
  rw [average_inner μ hv, ← integral_re]
  · apply integral_congr_ae
    filter_upwards [] with x
    rw [rankOne_apply, inner_smul_right, ← inner_conj_symm z (v x), Complex.mul_conj]
    rw [Complex.normSq_eq_norm_sq]
    exact RCLike.ofReal_re _
  · exact (innerSL ℂ z).integrable_comp
        ((ContinuousLinearMap.apply ℂ E z).integrable_comp (orbit_integrable μ hv))

omit [Group G] [MeasurableMul G] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
theorem average_nonneg {v : G → E} (hv : Continuous v) (z : E) :
    0 ≤ Complex.re (inner ℂ z (average μ v z)) := by
  rw [average_quadratic μ hv]
  exact integral_nonneg fun _ => sq_nonneg _

omit [Group G] [MeasurableMul G] [μ.IsMulLeftInvariant] in
theorem average_pos_of_inner {v : G → E} (hv : Continuous v) (z : E) (g : G)
    (hn : inner ℂ (v g) z ≠ 0) :
    0 < Complex.re (inner ℂ z (average μ v z)) := by
  rw [average_quadratic μ hv]
  have hc:Continuous (fun x => ‖inner ℂ (v x) z‖ ^ 2) := by fun_prop
  exact integral_pos_of_integrable_nonneg_ne_zero hc
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _ => sq_nonneg _) (by simpa using hn)

omit [μ.IsOpenPosMeasure] in
theorem average_commutes {v : G → E} (hv : Continuous v) (U : E →ₗᵢ[ℂ] E) (g : G)
    (hu : ∀ x, v (g * x) = U (v x)) (z : E) :
    U (average μ v z) = average μ v (U z) := by
  rw [average,integral_apply (orbit_integrable μ hv), integral_apply (orbit_integrable μ hv)]
  rw [← U.integral_comp_comm]
  rw [← integral_mul_left_eq_self (fun x => rankOne ℂ (v x) (v x) (U z)) g]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [rankOne_apply, hu, U.inner_map_map]

omit [CompleteSpace E] in
theorem moved_vector_nonzero_inner (U : E →ₗᵢ[ℂ] E) (z : E) (h : U z ≠ z) :
    inner ℂ z (U z-z) ≠ 0 := by
  intro hn
  rw [inner_sub_right] at hn
  have he : inner ℂ z (U z) = inner ℂ z z := sub_eq_zero.mp hn
  have hh := norm_sub_sq (𝕜:=ℂ) (U z) z
  have h' : inner ℂ (U z) z = inner ℂ z z := by
    rw [← inner_conj_symm (U z) z, he]
    simp
  rw [U.norm_map, h'] at hh
  have hz : ‖U z-z‖ ^ 2 = 0 := by
    rw [inner_self_eq_norm_sq_to_K] at hh
    rw [RCLike.re_ofReal_pow] at hh
    linarith
  exact h (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz)))

omit [Group G] [MeasurableMul G] [μ.IsMulLeftInvariant] in
theorem moved_average_pos {v : G → E} (hv : Continuous v) (U : E →ₗᵢ[ℂ] E) (g : G)
    (h : U (v g) ≠ v g) :
    0 < Complex.re (inner ℂ (U (v g)-v g) (average μ v (U (v g)-v g))) :=
  average_pos_of_inner μ hv _ g (moved_vector_nonzero_inner U (v g) h)

end FourierCompactRankAverage

end
end FourierBank
