/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Curvature in the planar slope chart

Homogeneity identifies the cost at a lattice vertex with the corresponding slope cost.
The estimates connect the tangent remainder in `aperture.tex`, (G) with δ = 1, to the
symmetric second differences in `intrinsic.tex`, Corollary `power`.
-/

public section

namespace FPPLattice

open CurvatureVariance Set Filter Asymptotics
open scoped Topology

/-- Homogeneity in the slope chart: `μ(n, y) = n g(y/n)`. -/
theorem norm_point_vtx_eq_mul_slopeCost (μ : PtNorm 1) (n : ℕ) (hn : 1 ≤ n) (y : ℤ) :
    μ.val (point (vtx n y)) = n * slopeCost μ ((y : ℝ) / n) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hpoint : point (vtx n y) = (n : ℝ) • pt2 1 ((y : ℝ) / n) := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change ((n : ℤ) : ℝ) = (n : ℝ) * 1
      rw [Int.cast_natCast, mul_one]
    · apply WithLp.ofLp_injective
      funext i
      change (y : ℝ) = (n : ℝ) * ((y : ℝ) / n)
      field_simp
  rw [hpoint, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hn']
  rfl

/-- Two-sided quadratic bounds of the tangent remainder at `t₀` give two-sided quadratic bounds of
the symmetric second difference there. -/
theorem secondDiff_bounds_of_curvatureBounds (μ : PtNorm 1) (t₀ κ K b₀ r : ℝ)
    (hG : ∀ v : ℝ, |v| ≤ r →
      κ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ K * v ^ 2) :
    ∀ u : ℝ, 0 < u → u ≤ r → κ * u ^ 2 ≤ secondDiff μ t₀ u ∧ secondDiff μ t₀ u ≤ K * u ^ 2 := by
  intro u hu hur
  have habs : |u| ≤ r := (abs_of_pos hu).trans_le hur
  obtain ⟨hl, hh⟩ := hG u habs
  obtain ⟨hl', hh'⟩ := hG (-u) ((abs_neg u).trans_le habs)
  rw [← sub_eq_add_neg, neg_sq, mul_neg] at hl' hh'
  unfold secondDiff
  constructor
  · linarith only [hl, hl']
  · linarith only [hh, hh']

private theorem secondDiff_abs (μ : PtNorm 1) (t u : ℝ) :
    secondDiff μ t |u| = secondDiff μ t u := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_nonpos hu]
    simp only [secondDiff, sub_eq_add_neg, neg_neg]
    rw [add_comm (slopeCost μ (t + -u))]

private theorem slopeCost_convexOn_univ (μ : PtNorm 1) :
    ConvexOn ℝ univ (slopeCost μ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hchart : pt2 1 (a • x + b • y) = a • pt2 1 x + b • pt2 1 y := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change (1 : ℝ) = a * 1 + b * 1
      simpa only [mul_one] using hab.symm
    · apply WithLp.ofLp_injective
      rfl
  change μ.val (pt2 1 (a • x + b • y)) ≤ a • μ.val (pt2 1 x) + b • μ.val (pt2 1 y)
  rw [hchart]
  exact μ.val.convexOn.2 (mem_univ _) (mem_univ _) ha hb hab

/-- Use the right derivative as a supporting slope. On the left, the left derivative
is already an upper bound for the secant slopes. -/
private theorem slopeCost_support (μ : PtNorm 1) (t : ℝ) :
    ∃ b : ℝ, ∀ v : ℝ, 0 ≤ slopeCost μ (t + v) - slopeCost μ t - b * v := by
  have hconv := slopeCost_convexOn_univ μ
  have ht : t ∈ interior (univ : Set ℝ) := by rw [interior_univ]; exact mem_univ t
  refine ⟨derivWithin (slopeCost μ) (Ioi t) t, fun v => ?_⟩
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · have hvt : t + v < t := by linarith only [hv]
    have hs := (hconv.slope_le_leftDeriv_of_mem_interior (mem_univ _) ht hvt).trans
      (hconv.leftDeriv_le_rightDeriv_of_mem_interior ht)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hvt)] at hs
    linarith only [hs]
  · simp only [add_zero, sub_self, mul_zero, le_refl]
  · have htv : t < t + v := by linarith only [hv]
    have hs := hconv.rightDeriv_le_slope_of_mem_interior ht (mem_univ _) htv
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr htv)] at hs
    linarith only [hs]

/-- Iterating the halving inequality improves a quadratic upper bound by a factor
of one half at every step. -/
private theorem le_zero_of_halving {f : ℝ → ℝ} {C r : ℝ}
    (hquad : ∀ v : ℝ, |v| ≤ r → f v ≤ C * v ^ 2)
    (hhalf : ∀ v : ℝ, |v| ≤ r → f v ≤ 2 * f (v / 2))
    (v : ℝ) (hv : |v| ≤ r) : f v ≤ 0 := by
  have hiter : ∀ n : ℕ, ∀ w : ℝ, |w| ≤ r → f w ≤ C * w ^ 2 * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simpa only [pow_zero, mul_one] using hquad
    | succ n ih =>
      intro w hw
      have hw' : |w / 2| ≤ r := by
        rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith only [hw, abs_nonneg w]
      calc
        f w ≤ 2 * f (w / 2) := hhalf w hw
        _ ≤ 2 * (C * (w / 2) ^ 2 * (1 / 2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left (ih _ hw') (by norm_num)
        _ = C * w ^ 2 * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  have hlim : Tendsto (fun n : ℕ => C * v ^ 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
  exact ge_of_tendsto hlim (Eventually.of_forall fun n => hiter n v hv)

/-- Uniform two-sided bounds of the second differences on a slope interval give, at every point of
it, the tangent-remainder bounds (G) with δ = 1. The witness is the derivative of the slope cost.
The upper bound at the base point first gives a coarse quadratic estimate and hence
differentiability. The bounds at the midpoints then give the sharp constants by halving. -/
theorem curvatureBounds_of_secondDiff_bounds (μ : PtNorm 1) (t₁ ρ κ K : ℝ) (hρ : 0 < ρ)
    (h : ∀ t : ℝ, |t - t₁| < ρ → ∀ u : ℝ, 0 < u → u < ρ →
      κ * u ^ 2 ≤ secondDiff μ t u ∧ secondDiff μ t u ≤ K * u ^ 2) :
    ∀ t₀ : ℝ, |t₀ - t₁| < ρ → ∃ b₀ r : ℝ, 0 < r ∧ ∀ v : ℝ, |v| ≤ r →
      κ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ K * v ^ 2 := by
  intro t₀ ht₀
  obtain ⟨b₀, hb₀⟩ := slopeCost_support μ t₀
  let r := (ρ - |t₀ - t₁|) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr ht₀)
  have hrρ : r < ρ := by
    dsimp [r]
    linarith only [hρ, abs_nonneg (t₀ - t₁)]
  let R := fun v : ℝ => slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v
  have hR : ∀ v : ℝ, |v| ≤ r → R v ≤ (2 * K) * v ^ 2 := by
    intro v hv
    by_cases hz : v = 0
    · simp [R, hz]
    have hd := (h t₀ ht₀ |v| (abs_pos.mpr hz) (hv.trans_lt hrρ)).2
    have hsum : R v + R (-v) = 2 * secondDiff μ t₀ |v| := by
      rw [secondDiff_abs]
      simp only [R, secondDiff, sub_eq_add_neg]
      ring
    rw [sq_abs] at hd
    exact (le_add_of_nonneg_right (hb₀ (-v))).trans (by rw [hsum]; linarith only [hd])
  have hmid : ∀ v : ℝ, |v| ≤ r →
      2 * (κ * (v / 2) ^ 2) ≤ R v - 2 * R (v / 2) ∧
        R v - 2 * R (v / 2) ≤ 2 * (K * (v / 2) ^ 2) := by
    intro v hv
    by_cases hz : v = 0
    · simp [R, hz]
    have hvhalf : |v / 2| ≤ |v| := by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith only [abs_nonneg v]
    have ht : |t₀ + v / 2 - t₁| < ρ := by
      rw [show t₀ + v / 2 - t₁ = (t₀ - t₁) + v / 2 by ring]
      have htri := abs_add_le (t₀ - t₁) (v / 2)
      have hsmall := hvhalf.trans hv
      dsimp [r] at hsmall
      linarith only [htri, hsmall, ht₀]
    obtain ⟨hl, hh⟩ := h (t₀ + v / 2) ht |v / 2|
      (abs_pos.mpr (div_ne_zero hz two_ne_zero)) ((hvhalf.trans hv).trans_lt hrρ)
    have hdiff : R v - 2 * R (v / 2) = 2 * secondDiff μ (t₀ + v / 2) |v / 2| := by
      rw [secondDiff_abs]
      unfold secondDiff
      rw [show t₀ + v / 2 + v / 2 = t₀ + v by ring, add_sub_cancel_right]
      dsimp [R]
      ring
    rw [sq_abs] at hl hh
    rw [hdiff]
    exact ⟨mul_le_mul_of_nonneg_left hl (by norm_num), mul_le_mul_of_nonneg_left hh (by norm_num)⟩
  have hderiv : HasDerivAt (slopeCost μ) b₀ t₀ := by
    apply hasDerivAt_iff_isLittleO_nhds_zero.mpr
    have hbig : R =O[𝓝 0] (fun v : ℝ => v ^ 2) := by
      refine isBigO_iff.mpr ⟨2 * K, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with v hv
      have hv' := Metric.mem_ball.mp hv
      rw [Real.dist_eq, sub_zero] at hv'
      rw [Real.norm_of_nonneg (hb₀ v), Real.norm_of_nonneg (sq_nonneg v)]
      exact hR v hv'.le
    simpa only [R, smul_eq_mul, mul_comm b₀] using
      hbig.trans_isLittleO (isLittleO_pow_id (by decide : 1 < 2))
  refine ⟨deriv (slopeCost μ) t₀, r, hr, fun v hv => ?_⟩
  rw [hderiv.deriv]
  constructor
  · have hle := le_zero_of_halving (f := fun w => κ * w ^ 2 - R w) (C := κ)
      (fun w _ => sub_le_self _ (hb₀ w)) (fun w hw => by
        nlinarith only [(hmid w hw).1]) v hv
    exact sub_nonpos.mp hle
  · have hle := le_zero_of_halving (f := fun w => R w - K * w ^ 2) (C := K)
      (fun w hw => by linarith only [hR w hw]) (fun w hw => by
        nlinarith only [(hmid w hw).2]) v hv
    exact sub_nonpos.mp hle

end FPPLattice
