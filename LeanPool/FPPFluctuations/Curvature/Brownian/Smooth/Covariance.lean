/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Smooth.Envelope
public import LeanPool.FPPFluctuations.Curvature.Brownian.Smooth.Projection
import LeanPool.FPPFluctuations.Curvature.Brownian.Smooth.Directions
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Cov.Argmax
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Cov.Monotone
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Law
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Conditional covariance with a Gaussian walk direction having nonnegative increments. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal BigOperators

theorem smooth_gaussian_tail_real_pos (M : ℝ) : 0 < (gaussianReal 0 1).real (Ici M) := by
  apply ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro h
  have hν := (gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)) h
  rw [Real.volume_Ici] at hν
  exact ENNReal.top_ne_zero hν

theorem smooth_integrable_argmax_mul_dot {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {K : ℕ} {W R : ℝ} (hW : 0 < W) (hR : 0 ≤ R) (v : ℝ≥0)
    (f : α → ℤ → ℝ) (hf : ∀ i, Measurable fun ω => f ω i) (x : ℝ) (w : GridEdge K → ℝ) :
    Integrable (fun z => smoothGridArgmax W R f x z * smoothGaussianDot w z.2)
      (P.prod (gaussIncrLaw (GridEdge K) v)) := by
  have hU : MemLp (smoothGridArgmax (K := K) W R f x) 2
      (P.prod (gaussIncrLaw (GridEdge K) v)) :=
    MemLp.of_bound (smooth_measurable_gridArgmax hR hW f hf x).aestronglyMeasurable R
      (Eventually.of_forall fun z => by
        simpa only [Real.norm_eq_abs] using smooth_abs_gridArgmax_le hR hW f x z)
  have hdot := (hasLaw_sum_mul_gaussIncrLaw (GridEdge K) v w).comp
    (measurePreserving_snd (μ := P) (ν := gaussIncrLaw (GridEdge K) v)).hasLaw
  exact hU.integrable_mul (hdot.memLp (memLp_id_gaussianReal' 2 (by norm_num)))

theorem smooth_gridArgmax_restore_eq {α : Type*} {K : ℕ} (W R : ℝ) (v : ℝ≥0)
    (f : α → ℤ → ℝ) (x : ℝ) (w : GridEdge K → ℝ) (z : α × (GridEdge K → ℝ)) (g : ℝ) :
    smoothGridArgmax W R f x (z.1, smoothGaussianRestore v w z.2 g) =
      largestArgmax (smoothGridSites W R) (fun y =>
        (x * y + (f z.1 (round (y * W)) +
          gridWalk (smoothGaussianResidual w z.2) (round (y * W)))) +
        g * (Real.sqrt v * gridWalk w (round (y * W)))) := by
  apply smooth_largestArgmax_congr
  intro y _
  dsimp only [smoothGaussianRestore]
  rw [smooth_gridWalk_add, gridWalk_smul]
  ring

theorem smooth_grid_covariance_lower {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {K : ℕ} {W R : ℝ} (hW : 0 < W) (hR : 0 ≤ R) (v : ℝ≥0)
    (f : α → ℤ → ℝ) (hf : ∀ i, Measurable fun ω => f ω i) (x : ℝ)
    (w : GridEdge K → ℝ) (hw : ∑ j, w j ^ 2 = 1) (hw₀ : ∀ j, 0 ≤ w j)
    (A : Set (α × (GridEdge K → ℝ))) (hA : MeasurableSet A) (M : ℝ) (hM : 0 ≤ M)
    (hu : ∀ z ∈ A, ∀ g : ℝ, M ≤ g →
      1 / 2 ≤ smoothGridArgmax W R f x (z.1, smoothGaussianRestore v w z.2 g))
    (hl : ∀ z ∈ A, ∀ g : ℝ, g ≤ -M →
      smoothGridArgmax W R f x (z.1, smoothGaussianRestore v w z.2 g) ≤ -1 / 2) :
    Real.sqrt v * ((2 * M * ((gaussianReal 0 1).real (Ici M)) ^ 2) *
      (P.prod (gaussIncrLaw (GridEdge K) v)).real A) ≤
      ∫ z, smoothGridArgmax W R f x z * smoothGaussianDot w z.2
        ∂(P.prod (gaussIncrLaw (GridEdge K) v)) := by
  let G := P.prod (gaussIncrLaw (GridEdge K) v)
  let N := gaussianReal 0 1
  let ρ := smooth_measurePreserving_gaussianRestore_prod P v w hw
  let U := smoothGridArgmax (K := K) W R f x
  let r (z : α × (GridEdge K → ℝ)) (g : ℝ) := U (z.1, smoothGaussianRestore v w z.2 g)
  let q := 2 * M * (N.real (Ici M)) ^ 2
  have hU (z : α × (GridEdge K → ℝ)) : |U z| ≤ R := smooth_abs_gridArgmax_le hR hW f x z
  have hr (z : α × (GridEdge K → ℝ)) : Monotone (r z) := by
    intro g g' hg
    dsimp only [r, U]
    rw [smooth_gridArgmax_restore_eq, smooth_gridArgmax_restore_eq]
    apply largestArgmax_mono _ (smooth_gridSites_nonempty (mul_nonneg hR hW.le)) _ _ _ hg
    intro y _ y' _ hyy'
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply smooth_gridWalk_monotone w hw₀
    rw [round_eq, round_eq]
    exact Int.floor_mono (add_le_add_left (mul_le_mul_of_nonneg_right hyy' hW.le) _)
  have hI := smooth_integrable_argmax_mul_dot P hW hR v f hf x w
  have key : (∫ z, U z * smoothGaussianDot w z.2 ∂G) =
      ∫ p : (α × (GridEdge K → ℝ)) × ℝ, r p.1 p.2 * (p.2 * Real.sqrt v) ∂(G.prod N) := by
    have hp := hI.aestronglyMeasurable
    rw [← ρ.map_eq] at hp
    have he := integral_map ρ.measurable.aemeasurable hp
    rw [ρ.map_eq] at he
    refine he.trans (integral_congr_ae (Eventually.of_forall fun p => ?_))
    exact congrArg (r p.1 p.2 * ·) (smooth_gaussianDot_restore v w hw p.1.2 p.2)
  have hIR : Integrable (fun p : (α × (GridEdge K → ℝ)) × ℝ =>
      r p.1 p.2 * (p.2 * Real.sqrt v)) (G.prod N) := by
    refine (ρ.hasLaw.integrable_comp hI).congr (Eventually.of_forall fun p => ?_)
    exact congrArg (r p.1 p.2 * ·) (smooth_gaussianDot_restore v w hw p.1.2 p.2)
  change Real.sqrt v * (q * G.real A) ≤ ∫ z, U z * smoothGaussianDot w z.2 ∂G
  have hInd : (∫ z, A.indicator (fun _ => q) z ∂G) = q * G.real A := by
    rw [integral_indicator_const q hA, smul_eq_mul, mul_comm]
  rw [key, integral_prod _ hIR, ← hInd]
  rw [← integral_const_mul]
  refine integral_mono ((integrable_const q).indicator hA |>.const_mul _) hIR.integral_prod_left ?_
  intro z
  change Real.sqrt v * A.indicator (fun _ => q) z ≤ ∫ g, r z g * (g * Real.sqrt v) ∂N
  rw [← show (∫ g, r z g * g ∂N) * Real.sqrt v =
      (∫ g, r z g * (g * Real.sqrt v) ∂N) by simp only [← mul_assoc, integral_mul_const]]
  rw [mul_comm (∫ g, r z g * g ∂N)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz]
    exact le_integral_mul_id_gaussianReal (r z) (hr z) R (fun g => hU _) M hM
      (hu z hz) (hl z hz)
  · rw [indicator_of_notMem hz]
    exact integral_mul_id_gaussianReal_nonneg (r z) (hr z) R (fun g => hU _)

theorem smooth_grid_covariance_nonneg {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {K : ℕ} {W R : ℝ} (hW : 0 < W) (hR : 0 ≤ R) (v : ℝ≥0)
    (f : α → ℤ → ℝ) (hf : ∀ i, Measurable fun ω => f ω i) (x : ℝ)
    (w : GridEdge K → ℝ) (hw : ∀ j, 0 ≤ w j) :
    0 ≤ ∫ z, smoothGridArgmax W R f x z * smoothGaussianDot w z.2
        ∂(P.prod (gaussIncrLaw (GridEdge K) v)) := by
  let d := Real.sqrt (∑ j, w j ^ 2)
  have hd₀ : 0 ≤ d := Real.sqrt_nonneg _
  by_cases hd : d = 0
  · have hsum : ∑ j, w j ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp hd
    have hz (j : GridEdge K) : w j = 0 := by
      have hh := Finset.single_le_sum (f := fun j => w j ^ 2) (fun j _ => sq_nonneg (w j))
        (Finset.mem_univ j)
      rw [hsum] at hh
      nlinarith only [hh, sq_nonneg (w j)]
    simp only [smoothGaussianDot, hz, zero_mul, Finset.sum_const_zero, mul_zero, integral_zero,
      le_rfl]
  · have hd' := lt_of_le_of_ne hd₀ (Ne.symm hd)
    let e (j : GridEdge K) := w j / d
    have he : ∑ j, e j ^ 2 = 1 := by
      simp only [e, div_pow, ← Finset.sum_div]
      rw [Real.sq_sqrt (by positivity : 0 ≤ ∑ j, w j ^ 2), div_self]
      exact fun he => hd (by change Real.sqrt (∑ j, w j ^ 2) = 0; rw [he, Real.sqrt_zero])
    have he₀ (j : GridEdge K) : 0 ≤ e j := div_nonneg (hw j) hd₀
    have h := smooth_grid_covariance_lower P hW hR v f hf x e he he₀ ∅ MeasurableSet.empty 0 le_rfl
      (fun _ hz => hz.elim) (fun _ hz => hz.elim)
    simp only [mul_zero, zero_mul] at h
    have hdot (ξ : GridEdge K → ℝ) : smoothGaussianDot w ξ = d * smoothGaussianDot e ξ := by
      unfold smoothGaussianDot
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [e]
      field_simp
    simp_rw [hdot, mul_left_comm (smoothGridArgmax W R f x _), integral_const_mul]
    exact mul_nonneg hd₀ h

end FPPCurvature
