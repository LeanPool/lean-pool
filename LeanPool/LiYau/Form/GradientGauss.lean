/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.WBEInterior
public import LeanPool.LiYau.Form.GaussianTime
public import LeanPool.LiYau.GaussianNeighborhood
public import LeanPool.LiYau.Form.GGBRows

/-! # Condition (iii) implies the Gaussian gradient estimate (iv) -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Kernel
variable (K : h.Kernel p)
include K m
variable (hc : 1 ≤ c)
    (Dbl : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R →
      μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r))
    (hC : 0 ≤ C) (W : h.HasWBE d p R C) (hR : 0 < R)
include hc Dbl hC W hR
open ShortTimeKernel

variable {t : ℝ}

theorem wbe_row_laplacian (ht : 0 < t) (j : t ≤ R ^ 2) (x : X) :
    D.BoundedLaplacian (p t x) (fun y => iteratedDeriv 1 (fun s => p s x y) t) := by
  have v := timeCost_pos hc hC
  have b := tailScale_pos c
  obtain ⟨M,i⟩ := K.rowBound_wbe h d m hc Dbl hC W hR _ ht x
  refine ⟨⟨K.formRow 0 t x,K.rowD 1 t x,K.row_rep h ht x,?_,?_⟩,
    ⟨M,fun y => by rw [abs_of_pos (K.pos _ ht x y)];exact i y⟩,
    timeCost hc hC / t * (μ (ball x (√t))).toReal⁻¹,by positivity,?_⟩
  · rw [← K.j_formRow 1 ht]
    exact K.point_version 1 ht x
  · rw [K.j_formRow 0 ht]
    exact K.rowD_operator 0 ht x
  filter_upwards with y
  exact (K.wbe_time_gaussian h d m hc Dbl hC W hR ht j x y).trans
    (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))

/-- The cost of the Gaussian estimate for the spatial gradient of a kernel row. -/
def spatialCost (hc : 1 ≤ c) (hC : 0 ≤ C) :=
  interiorCost c C * ((wbeHeight hc hC + timeCost hc hC)*exp 1)

theorem wbe_spatial_gaussian (ht : 0 < t) (j : t ≤ R ^ 2) (x : X) :
    ∀ᵐ y ∂μ, √(h.localGamma d (p t x) y) ≤
      spatialCost hc hC / √t * (μ (ball x (√t))).toReal⁻¹ *
        exp (-(dist x y^2/(128*tailScale c*t))) := by
  have a := wbeHeight_pos hc hC
  have b := timeCost_pos hc hC
  have l := tailScale_pos c
  have e : 1 ≤ 64*tailScale c := by linarith [show 16 ≤ tailScale c from le_max_right _ _]
  have k := sqrt_pos.mpr ht
  let V := (μ (ball x (√t))).toReal⁻¹
  have v : 0 ≤ V := by unfold V; positivity
  let g := fun y => iteratedDeriv 1 (fun s => p s x y) t
  have m₁ : Continuous (p t x) := (K.spatial _ ht).comp (continuous_const.prodMk continuous_id)
  have m₂ : Continuous g := (K.point_joint 1).comp_continuous
    (by fun_prop : Continuous fun y => ((t,x,y) : ℝ × X × X)) (fun _ => ⟨ht,mem_univ _⟩)
  apply ae_ball_center (half_pos k) (by fun_prop)
  intro o
  let E := exp (-(dist x o^2/(128*tailScale c*t)))
  have ep : 0 < E := exp_pos _
  let M := (wbeHeight hc hC + timeCost hc hC)*V*(exp 1*E)
  have f (y) (hy : y ∈ ball o (√t)) : |p t x y| ≤ M := by
    rw [abs_of_pos (K.pos _ ht x y)]
    have r := gaussian_neighborhood ht (show 0 < 16*tailScale c by positivity)
      (by linarith : 16*tailScale c ≤ 64*tailScale c) e x hy
    rw [show 2*(64*tailScale c)=128*tailScale c by ring] at r
    exact (K.wbe_gaussian_upper h d m hc Dbl hC W hR ht j x y).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right b.le) v) r
        (exp_pos _).le (by positivity))
  have w : ∀ᵐ y ∂μ, y ∈ ball o (√t) → |g y| ≤ M/(√t)^2 := by
    rw [sq_sqrt ht.le]
    filter_upwards with y hy
    have r := gaussian_neighborhood ht (show 0 < 64*tailScale c by positivity) le_rfl e x hy
    rw [show 2*(64*tailScale c)=128*tailScale c by ring] at r
    refine (K.wbe_time_gaussian h d m hc Dbl hC W hR ht j x y).trans ?_
    unfold M V
    rw [← div_mul_eq_mul_div,← div_mul_eq_mul_div]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left a.le) ht.le) v) r
      (exp_pos _).le (by positivity)
  have u := K.wbe_interior h d m hc Dbl hC W hR k ((sqrt_le_sqrt j).trans_eq (sqrt_sq hR.le))
    (K.wbe_row_laplacian h d m hc Dbl hC W hR ht j x) m₁.measurable m₂.measurable
    (show 0 ≤ M by unfold M; positivity) f w
  filter_upwards [u] with z hz hzo
  refine (hz hzo).trans_eq ?_
  unfold M V E spatialCost
  ring

/-- A common gradient constant controlling the spatial bound and tail scale. -/
def gradientCost (hc : 1 ≤ c) (hC : 0 ≤ C) :=
  max (128*tailScale c) (spatialCost hc hC)

omit K m hc Dbl hC W hR in
theorem gradientCost_pos (hc : 1 ≤ c) (hC : 0 ≤ C) : 0 < gradientCost hc hC := by
  have := tailScale_pos c
  unfold gradientCost
  positivity

theorem wbe_to_ggb : h.HasGGB d p R (gradientCost hc hC) := by
  intro t ht j x
  refine ⟨.of_global (K.column_rep h ht x), ?_⟩
  have e : (fun y => p t y x) = p t x := funext fun y => K.symm _ ht y x
  rw [e]
  filter_upwards [K.wbe_spatial_gaussian h d m hc Dbl hC W hR ht j x] with y hy
  apply hy.trans
  have z := tailScale_pos c
  have l := gradientCost_pos hc hC
  rw [dist_comm y x,show gradientCost hc hC / (√t * (μ (ball x (√t))).toReal) =
    gradientCost hc hC / √t * (μ (ball x (√t))).toReal⁻¹ by
      rw [div_mul_eq_div_div, div_eq_mul_inv (gradientCost hc hC / √t)]]
  apply mul_le_mul _ _ (exp_pos _).le (by positivity)
  · gcongr; exact le_max_right _ _
  rw [exp_le_exp,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)

end Kernel
end
end LiYau.FormData.IsDirichlet
