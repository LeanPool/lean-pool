/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PoincareKernel
public import LeanPool.LiYau.Form.GaussianKernel
public import LeanPool.LiYau.MainForms
public import LeanPool.LiYau.PoincareA

/-! # Theorem A(a)–(c) for the complete intrinsic form -/

@[expose] public section

namespace LiYau

theorem vg_power {A δ θ q : ℝ} (a : 0 ≤ A) (b : 0 < δ) (c : 0 < θ) (u : 1 ≤ q) (L : ℝ) :
    vg A δ θ q L ≤ vg A δ θ 1 0 * q ^ (2*A/δ) * Real.exp L := by
  have i : 0 < q := by linarith
  have j : 1 + δ / (4*θ) * q^2 ≤ (1 + δ / (4*θ)) * q^2 := by nlinarith
  unfold vg
  rw [one_pow,mul_one,zero_add,show 2*A/δ = (2:ℕ)*(A/δ) by push_cast; ring,
    Real.rpow_natCast_mul i.le,Real.exp_add]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) j (by positivity : 0 ≤ A/δ))
      (by norm_num : (0:ℝ) ≤ 4)) (by positivity)) ?_
  rw [Real.mul_rpow (by positivity) (sq_nonneg _)]
  exact le_of_eq (by ring)
end LiYau

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

open Real Metric
namespace Kernel
variable {A Λ δ ε r R : ℝ} {o : X}
include K m

theorem conservative (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (ht : 0 < t) (x : X) : ∫ y, p t x y ∂μ = 1 := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.intrinsicGradient h d m
  have a : G.LY A Λ δ := (K.intrinsicHeat_LY_iff h d m A Λ δ).mpr L
  rw [← K.intrinsicHeat_pos_eq h d m ht]
  exact G.conservative hA hΛ hδ a ht x

theorem volume_growth (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (x : X) (hr : 0 < r) (j : r ≤ R) :
    (μ (ball x R)).toReal ≤ vg A δ (thetaA A) 1 0 * (R/r) ^ (2*A/δ) *
      exp (√Λ * R) * (μ (ball x r)).toReal := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.intrinsicGradient h d m
  have a : G.LY A Λ δ := (K.intrinsicHeat_LY_iff h d m A Λ δ).mpr L
  obtain ⟨i,_,k⟩ := thetaA_spec hA
  exact (G.volume_growth' hA hΛ hδ i k a x hr j).trans
    (mul_le_mul_of_nonneg_right (vg_power hA.le hδ i ((one_le_div hr).mpr j) _)
      ENNReal.toReal_nonneg)

theorem volume_entropy (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (x : X) (u : 0 < ε) :
    ∀ᶠ R in atTop, Real.log (μ (ball x R)).toReal ≤ (√Λ + ε) * R := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.intrinsicGradient h d m
  have a : G.LY A Λ δ := (K.intrinsicHeat_LY_iff h d m A Λ δ).mpr L
  obtain ⟨i,_,k⟩ := thetaA_spec hA
  exact G.volume_entropy hA hΛ hδ i k a x u


theorem gaussian_bounds (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (u : 0 < ε) (ht : 0 < t) (x y : X) :
    let V := Real.sqrt ((μ (ball x (√t))).toReal * (μ (ball y (√t))).toReal)
    let C := max (A/(2*δ) + 1/δ) (δ/2)
    (2 * thetaA A) ^ (A/δ) * exp (-(A/(2*δ))) / 4 / V *
      exp (-(C * Λ * t) - C * (dist x y ^ 2 / t)) ≤ p t x y ∧
    p t x y ≤ GaussianKernel.CUeps A δ ε / V *
      exp (ε * Λ * t - dist x y ^ 2 / ((4 + ε) * t)) := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.intrinsicGradient h d m
  have a : G.LY A Λ δ := (K.intrinsicHeat_LY_iff h d m A Λ δ).mpr L
  obtain ⟨i,j,k⟩ := thetaA_spec hA
  rw [← K.intrinsicHeat_pos_eq h d m ht]
  exact ⟨G.gaussian_lower_paper' hA hΛ hδ i j k a ht x y,
    ((K.intrinsicGaussian h d m).gaussian_upper_explicit hδ u).2 _ hΛ a t ht x y⟩

end Kernel
end
end LiYau.FormData.IsDirichlet
