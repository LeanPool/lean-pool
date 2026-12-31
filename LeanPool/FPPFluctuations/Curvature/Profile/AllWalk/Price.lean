/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegLocal.Norm
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.Convex.Extrema

/-! Tangent support and the deterministic price of transverse displacement (pl:2336–2339). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

theorem allWalk_tangent_support (μ : PtNorm 1) (t b : ℝ) {U : ℝ} (hU : 0 < U)
    (hlocal : ∀ u : ℝ, 0 < u → u ≤ U →
      0 ≤ regTangent μ t b u ∧ 0 ≤ regTangent μ t b (-u)) :
    ∀ y : ℝ, slopeCost μ t + b * (y - t) ≤ slopeCost μ y := by
  let f := fun y : ℝ => slopeCost μ y - b * (y - t)
  have hc : ConvexOn ℝ univ f := by
    refine ⟨convex_univ, fun x _ y _ a d ha hd had => ?_⟩
    have hh := (slopeCost_convexOn μ).2 (mem_univ x) (mem_univ y) ha hd had
    change slopeCost μ (a • x + d • y) - b * (a • x + d • y - t) ≤
      a • (slopeCost μ x - b * (x - t)) + d • (slopeCost μ y - b * (y - t))
    simp only [smul_eq_mul] at hh ⊢
    have he : a * x + d * y - t = a * (x - t) + d * (y - t) := by
      have h := congrArg (fun z : ℝ => z * t) had
      nlinarith only [h]
    rw [he]
    linarith only [hh]
  have hm : IsLocalMin f t := by
    apply Filter.mem_of_superset (Metric.ball_mem_nhds _ hU)
    intro y hy
    have hy' : |y - t| < U := by simpa only [Metric.mem_ball, Real.dist_eq] using hy
    change f t ≤ f y
    rcases lt_trichotomy (y - t) 0 with h | h | h
    · have hpos : 0 < -(y - t) := neg_pos.mpr h
      have hh := (hlocal _ hpos (by rw [abs_of_neg h] at hy'; exact hy'.le)).2
      rw [neg_neg] at hh
      unfold regTangent at hh
      rw [show t + (y - t) = y by ring] at hh
      dsimp [f]
      linarith
    · have : y = t := sub_eq_zero.mp h
      rw [this]
    · have hh := (hlocal _ h (by exact (abs_of_pos h ▸ hy').le)).1
      unfold regTangent at hh
      rw [show t + (y - t) = y by ring] at hh
      dsimp [f]
      linarith
  intro y
  have hh : f t ≤ f y := (IsMinOn.of_isLocalMin_of_convex_univ hm hc) y
  dsimp [f] at hh
  linarith

theorem allWalk_reducedNorm_bounds (μ : PtNorm 1) {m t c p U D : ℝ} (hm : 0 < m)
    (hc : 0 < c) (hp : 1 ≤ p) (hD : 24 ≤ D)
    (htangent : ∀ u : ℝ, 0 < u → u ≤ U →
      c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) u ∧
      c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) (-u))
    (hpower : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ U →
      c * (v / u) ^ p * secondDiff μ t u ≤ secondDiff μ t v)
    (x y : Vertex 1) :
    let n := (y.1 : ℝ) - (x.1 : ℝ)
    let q := scaleR μ m t
    let d := regTransverse t x y
    m / 2 ≤ n → n ≤ 6 * m → |d| / n ≤ U →
    let R := μ.val (point y - point x) - regLinear μ t (deriv (slopeCost μ) t) x y
    0 ≤ R ∧ (D / 2 * q ^ 2 ≤ |d| → c ^ 2 / 24 * D * q ≤ R) := by
  intro n q d hn₀ hn₁ hu R
  have hn : 0 < n := by linarith
  have hspec := Provider.scaleR_spec μ hm t
  have hq : 0 < q := hspec.1
  let k := d / n
  let u := q ^ 2 / m
  have hku : |k| ≤ U := by simpa [k, abs_div, abs_of_pos hn] using hu
  have hnorm : R = n * regTangent μ t (deriv (slopeCost μ) t) k :=
    regLocal_reducedNorm_eq μ t _ x y hn
  have ht : c * secondDiff μ t |k| ≤ regTangent μ t (deriv (slopeCost μ) t) k := by
    rcases lt_trichotomy k 0 with h | h | h
    · simpa only [abs_of_neg h, neg_neg] using (htangent (-k) (neg_pos.mpr h)
        (by rwa [abs_of_neg h] at hku)).2
    · simp [h, secondDiff_zero_right, regTangent]
    · simpa only [abs_of_pos h] using (htangent k h (by rwa [abs_of_pos h] at hku)).1
  refine ⟨?_, fun hfar => ?_⟩
  · rw [hnorm]
    exact mul_nonneg hn.le ((mul_nonneg hc.le (secondDiff_nonneg μ t _)).trans ht)
  · have hu₀ : 0 < u := by dsimp [u]; positivity
    have hku' : (D / 12) * u ≤ |k| := by
      rw [show |k| = |d| / n by simp [k, abs_div, abs_of_pos hn]]
      apply (le_div_iff₀ hn).2
      have hh := mul_le_mul_of_nonneg_left hn₁ (show 0 ≤ D / 12 * u by positivity)
      refine hh.trans (le_trans ?_ hfar)
      dsimp [u]
      field_simp
      ring_nf
      exact le_rfl
    have hratio : D / 12 ≤ |k| / u := (le_div_iff₀ hu₀).2 hku'
    have hratio₁ : 1 ≤ |k| / u := by linarith
    have huk : u ≤ |k| := by
      have := (le_div_iff₀ hu₀).1 hratio₁
      simpa using this
    have hpow : D / 12 ≤ (|k| / u) ^ p := hratio.trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hratio₁ hp)
    have hdiff : m * secondDiff μ t u = q := hspec.2
    have hu₂ : 0 ≤ secondDiff μ t u := secondDiff_nonneg _ _ _
    rw [hnorm]
    calc c ^ 2 / 24 * D * q = (m / 2) * (c * (c * (D / 12) * secondDiff μ t u)) := by
          rw [← hdiff]; ring
      _ ≤ n * (c * (c * (|k| / u) ^ p * secondDiff μ t u)) := by gcongr
      _ ≤ n * (c * secondDiff μ t |k|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpower u |k| hu₀ huk hku) hc.le) hn.le
      _ ≤ _ := mul_le_mul_of_nonneg_left ht hn.le

end FPPCurvature
