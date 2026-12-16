/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Smooth.GridMaximum
import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Crossing
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Subsample
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Law

/-! Realization of the truncated Gaussian objective on any larger increment window. -/

@[expose] public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory CurvatureVariance FPPLattice
open scoped NNReal

/-- The pathwise Gaussian objective, realized on the increment window of size `K`. -/
noncomputable def smoothGaussMaximum {K : ℕ} (μ : PtNorm 1) (n : ℕ) (t : ℝ)
    {R : ℝ} (hR : 0 ≤ R) (hW : 0 ≤ scaleW μ n t) (x : ℝ)
    (z : Config 1 × (GridEdge K → ℝ)) : ℝ :=
  smoothGridMaximum (smooth_gridSites_nonempty (mul_nonneg hR hW))
    (fun i => -costField μ n t z.1 i + gridWalk z.2 i) x

theorem smooth_measurable_gaussMaximum {K : ℕ} (μ : PtNorm 1) (n : ℕ) (t : ℝ)
    {R : ℝ} (hR : 0 ≤ R) (hW : 0 ≤ scaleW μ n t) (x : ℝ) :
    Measurable (smoothGaussMaximum (K := K) μ n t hR hW x) :=
  smooth_measurable_gridMaximum _ _ (fun i =>
    ((loc_measurable_costField μ n t i).comp measurable_fst).neg.add
      ((measurable_gridWalk i).comp measurable_snd)) x

theorem smooth_gaussMaximum_shift {K : ℕ} (μ : PtNorm 1) (n : ℕ) (t : ℝ)
    {R : ℝ} (hR : 0 ≤ R) (hW : 0 < scaleW μ n t) (hK : R * scaleW μ n t ≤ K)
    (x b : ℝ) (z : Config 1 × (GridEdge K → ℝ)) :
    smoothGaussMaximum μ n t hR hW.le (x + b) z =
      smoothGaussMaximum μ n t hR hW.le x (z.1, z.2 + fun _ => b / scaleW μ n t) :=
  (smooth_gridMaximum_add_const hW hK _ (fun ω i => -costField μ n t ω i) z.1 z.2 x b).symm

theorem smooth_jGauss_eq_integral_larger_window {K : ℕ} (μ : PtNorm 1)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (n : ℕ) (t σ : ℝ)
    {R : ℝ} (hR : 0 ≤ R) (hW : 0 < scaleW μ n t) (hK : ⌈R * scaleW μ n t⌉₊ ≤ K)
    (x : ℝ) :
    jGauss μ P n t σ R x =
      ∫ z, smoothGaussMaximum (K := K) μ n t hR hW.le x z
        ∂(P.prod (gaussIncrLaw (GridEdge K) (Real.toNNReal (σ ^ 2 / scaleW μ n t)))) := by
  let W := scaleW μ n t
  let L := ⌈R * W⌉₊
  let v := Real.toNNReal (σ ^ 2 / W)
  let I := ↥(Finset.Icc (-(L : ℤ)) (L : ℤ))
  let p (M : ℕ) (ξ : GridEdge M → ℝ) (i : I) := gridWalk ξ i.val
  have hp (M : ℕ) : Measurable (p M) := Measurable.of_eval fun i => measurable_gridWalk i.val
  have hmap : (gaussIncrLaw (GridEdge K) v).map (p K) =
      (gaussIncrLaw (GridEdge L) v).map (p L) := by
    simpa only [p, Nat.cast_one, one_mul] using
      gaussIncrLaw_map_gridWalk_mul K L 1 le_rfl (by simpa only [one_mul] using hK) v
  classical
  let extend (a : I → ℝ) (i : ℤ) := if hi : i ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) then a ⟨i, hi⟩ else 0
  let hs := smooth_gridSites_nonempty (mul_nonneg hR hW.le)
  let f (z : Config 1 × (I → ℝ)) :=
    smoothGridMaximum hs (fun i => -costField μ n t z.1 i + extend z.2 i) x
  have hm : Measurable f := by
    apply smooth_measurable_gridMaximum
    intro i
    apply ((loc_measurable_costField μ n t i).comp measurable_fst).neg.add
    by_cases hi : i ∈ Finset.Icc (-(L : ℤ)) (L : ℤ)
    · simp only [extend, dite_eq_left hi]
      exact (measurable_pi_apply (⟨i, hi⟩ : I)).comp measurable_snd
    · simpa only [extend, dite_eq_right hi] using (measurable_const (a := (0 : ℝ)))
  have he (M : ℕ) (z : Config 1 × (GridEdge M → ℝ)) :
      f (Prod.map id (p M) z) = smoothGaussMaximum μ n t hR hW.le x z := by
    unfold f smoothGaussMaximum smoothGridMaximum
    apply Finset.sup'_congr hs rfl
    intro y hy
    have hi := (smooth_gridSite_index hW hy).1
    have hil := smooth_gridIndices_le_window (Nat.le_ceil (R * W)) hi
    have hmem : round (y * scaleW μ n t) ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) :=
      Finset.mem_Icc.mpr (abs_le.mp hil)
    simp only [Prod.map, id_eq, extend, dite_eq_left hmem, p]
  have hrep (M : ℕ) :
      ∫ z, smoothGaussMaximum (K := M) μ n t hR hW.le x z
        ∂(P.prod (gaussIncrLaw (GridEdge M) v)) =
      ∫ z, f z ∂(P.prod ((gaussIncrLaw (GridEdge M) v).map (p M))) := by
    have hprod := Measure.map_prod_map P (gaussIncrLaw (GridEdge M) v) measurable_id (hp M)
    rw [Measure.map_id] at hprod
    rw [hprod]
    rw [integral_map (measurable_id.prodMap (hp M)).aemeasurable hm.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => (he M z).symm)
  rw [smooth_jGauss_eq_integral_max μ P n t σ R hW hR]
  change (∫ z, smoothGaussMaximum (K := L) μ n t hR hW.le x z ∂(P.prod (gaussIncrLaw _ v))) =
    ∫ z, smoothGaussMaximum (K := K) μ n t hR hW.le x z ∂(P.prod (gaussIncrLaw _ v))
  rw [hrep L, hrep K, hmap]

end FPPCurvature
