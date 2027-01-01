/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Second
public import LeanPool.LiYau.PositiveSlope
public import LeanPool.LiYau.Form.WBEGaussian

/-! # Gaussian time derivative estimates without a Li–Yau hypothesis -/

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

theorem quarter_diagonal (hc : 1 ≤ c)
    (Dbl : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R →
      μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r))
    (hR : 0 < R) {t : ℝ} (ht : 0 < t) (j : t ≤ R ^ 2) (x : X) :
    (μ (ball x (√(t/4)))).toReal⁻¹ ≤ c * c * (μ (ball x (√t))).toReal⁻¹ := by
  let G := K.intrinsicShort h d m
  have z := G.volume_half hc Dbl hR (half_pos ht) ((half_le_self ht.le).trans j) x
  rw [show t/2/2=t/4 by ring] at z
  rw [mul_assoc]
  exact z.trans (mul_le_mul_of_nonneg_left (G.volume_half hc Dbl hR ht j x) (by linarith))

variable {s t : ℝ}
omit m [μ.IsOpenPosMeasure] [CompleteSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [μ.Regular] [SigmaFinite μ] in
theorem time_from_diagonal (ht : 0 < t) (x y : X) {w : ℝ} (hw : 0 ≤ w) :
    |iteratedDeriv 1 (fun r => p r x y) t| ≤
      p t x y / (t/2 * exp (-w)) +
        64/t^2 * (p (t/4) x x + p (t/4) y y) * (t/2 * exp (-w)) := by
  have i : t/2 * exp (-w) ≤ t/2 :=
    mul_le_of_le_one_right (half_pos ht).le (exp_le_one_iff.mpr (neg_nonpos.mpr hw))
  have a : 0 < p (t/4) x x := K.pos _ (by positivity) x x
  have b : 0 < p (t/4) y y := K.pos _ (by positivity) y y
  apply positive_slope (a := t/2) (b := 2*t) (h := iteratedDeriv 2 (fun r => p r x y))
    (by positivity) (by linarith) (by linarith) (by positivity)
  · exact fun r hr => (K.pos _ ((half_pos ht).trans_le hr.1) x y).le
  · intro r hr
    simpa only [iteratedDeriv_zero] using K.point_deriv 0 ((half_pos ht).trans_le hr.1) x y
  · exact fun r hr => K.point_deriv 1 ((half_pos ht).trans_le hr.1) x y
  exact fun r hr => K.second_diagonal ht hr.1 x y

variable (hc : 1 ≤ c)
    (Dbl : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R →
      μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r))
    (hC : 0 ≤ C) (W : h.HasWBE d p R C) (hR : 0 < R)
include hc Dbl hC W hR
open ShortTimeKernel

/-- The cost of the Gaussian estimate on the time derivative of the heat kernel. -/
def timeCost (hc : 1 ≤ c) (hC : 0 ≤ C) :=
  2*wbeHeight hc hC + 32*wbeHeight hc hC*(c*c)*(1+centerCost c (32*tailScale c))

omit K m hc Dbl hC W hR in
theorem timeCost_pos (hc : 1 ≤ c) (hC : 0 ≤ C) : 0 < timeCost hc hC := by
  have i := wbeHeight_pos hc hC
  unfold timeCost centerCost
  positivity

theorem wbe_time_gaussian (ht : 0 < t) (j : t ≤ R ^ 2) (x y : X) :
    |iteratedDeriv 1 (fun r => p r x y) t| ≤ timeCost hc hC / t *
      (μ (ball x (√t))).toReal⁻¹ * exp (-(dist x y^2/(64*tailScale c*t))) := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let G := K.intrinsicShort h d m
  let w := dist x y^2/(32*tailScale c*t)
  let V := fun x => (μ (ball x (√t))).toReal⁻¹
  let H := wbeHeight hc hC
  have z := tailScale_pos c
  have l : 0 < H := wbeHeight_pos hc hC
  have i : 0 ≤ w := by unfold w; positivity
  have a : p t x y ≤ H * V x * exp (-w) * exp (-w) := by
    refine (K.wbe_gaussian_upper h d m hc Dbl hC W hR ht j x y).trans_eq ?_
    rw [mul_assoc (H * V x),← exp_add]
    unfold w
    rw [show -(dist x y^2/(32*tailScale c*t)) + -(dist x y^2/(32*tailScale c*t)) =
      -(dist x y^2/(16*tailScale c*t)) by ring]
  have b (u : X) : p (t/4) u u ≤ H * (c*c) * V u := by
    have r := K.wbe_gaussian_upper h d m hc Dbl hC W hR
      (by positivity : 0 < t/4) (by linarith) u u
    simp only [dist_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,neg_zero,exp_zero,mul_one] at r
    rw [mul_assoc]
    exact r.trans (mul_le_mul_of_nonneg_left (K.quarter_diagonal h d m hc Dbl hR ht j u) l.le)
  have f := G.center_volume hc Dbl hR ht j x y (show 0 < 32*tailScale c by positivity)
  rw [show 2*(32*tailScale c) = 64*tailScale c by ring] at f
  let E := exp (-(dist x y^2/(64*tailScale c*t)))
  have g : V x * exp (-w) ≤ V x * E := by
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ V x by unfold V; positivity)
    unfold E w
    rw [exp_le_exp,neg_le_neg_iff]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    gcongr; norm_num
  have u : (V x + V y) * exp (-w) ≤ (1+centerCost c (32*tailScale c))*V x*E := by
    rw [add_mul,add_mul,one_mul,add_mul]
    exact add_le_add g f
  refine (K.time_from_diagonal h ht x y i).trans ?_
  apply le_trans (add_le_add (div_le_div_of_nonneg_right a (by positivity : 0 ≤ t/2 * exp (-w)))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (b x) (b y))
      (by positivity : 0 ≤ 64/t^2)) (by positivity : 0 ≤ t/2 * exp (-w))))
  have r := add_le_add (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 2*H/t))
    (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 32*H*(c*c)/t))
  change _ ≤ (2*H + 32*H*(c*c)*(1+centerCost c (32*tailScale c)))/t * V x * E
  convert r using 1
  · field_simp; ring
  ring

end Kernel
end
end LiYau.FormData.IsDirichlet
