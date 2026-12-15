/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.IntPowerScale.Comparison
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convex tangent remainders and scale tests for the short comparison. -/

public section

open Set CurvatureVariance

namespace FPPLattice

/-- Write a secant difference as its length times an interior derivative. -/
private theorem regDouble_secant (μ : PtNorm 1) (hd : Differentiable ℝ (slopeCost μ))
    {x y : ℝ} (hxy : x < y) :
    ∃ a ∈ Ioo x y, slopeCost μ y - slopeCost μ x = deriv (slopeCost μ) a * (y - x) := by
  obtain ⟨a, ha, he⟩ := exists_deriv_eq_slope (slopeCost μ) hxy hd.continuous.continuousOn
    hd.differentiableOn
  exact ⟨a, ha, ((eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp he).symm⟩

theorem regDouble_support (μ : PtNorm 1) (hd : Differentiable ℝ (slopeCost μ))
    (hm : Monotone (deriv (slopeCost μ))) (t s : ℝ) :
    slopeCost μ t + deriv (slopeCost μ) t * (s - t) ≤ slopeCost μ s := by
  rcases lt_trichotomy t s with h | rfl | h
  · obtain ⟨a, ha, he⟩ := regDouble_secant μ hd h
    linarith only [he, mul_le_mul_of_nonneg_right (hm ha.1.le) (sub_pos.mpr h).le]
  · simp
  · obtain ⟨a, ha, he⟩ := regDouble_secant μ hd h
    have hl := mul_le_mul_of_nonneg_right (hm ha.2.le) (sub_pos.mpr h).le
    linarith only [he, hl, show deriv (slopeCost μ) t * (t - s) =
      -(deriv (slopeCost μ) t * (s - t)) by ring]

private theorem regDouble_remainder_bounds (μ : PtNorm 1) (hd : Differentiable ℝ (slopeCost μ))
    (hm : StrictMono (deriv (slopeCost μ))) {t u : ℝ} (hu : 0 < u) :
    let b := deriv (slopeCost μ)
    0 < regTangent μ t (b t) u ∧
      regTangent μ t (b t) u ≤ u * (b (t + u) - b t) := by
  obtain ⟨a, ha, he⟩ := regDouble_secant μ hd (lt_add_of_pos_right t hu)
  rw [add_sub_cancel_left] at he
  dsimp only [regTangent]
  have hup := mul_le_mul_of_nonneg_right (hm.monotone ha.2.le) hu.le
  have hlo := mul_lt_mul_of_pos_right (hm ha.1) hu
  constructor <;> linarith only [he, hlo, hup,
    show u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) t) =
      deriv (slopeCost μ) (t + u) * u - deriv (slopeCost μ) t * u by ring]

theorem regDouble_uniform_remainder (μ : PtNorm 1) (hd : Differentiable ℝ (slopeCost μ))
    (hm : StrictMono (deriv (slopeCost μ))) (hc : Continuous (deriv (slopeCost μ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : ℝ, 0 < U ∧ U ≤ 1 / 4 ∧ ∀ t : ℝ, |t| ≤ 7 / 4 → ∀ u : ℝ, 0 < u → u ≤ U →
      let e := regTangent μ t (deriv (slopeCost μ) t) u
      0 < e ∧ e ≤ ε * u := by
  have huc := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous
    hc.continuousOn
  obtain ⟨d, hd₀, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨min (d / 2) (1 / 4), lt_min (half_pos hd₀) (by norm_num), min_le_right _ _, ?_⟩
  intro t ht u hu hU
  have ht' := abs_le.mp ht
  have hu₄ := hU.trans (min_le_right _ _)
  have he := regDouble_remainder_bounds μ hd hm (t := t) hu
  refine ⟨he.1, he.2.trans ?_⟩
  have hdist : dist (t + u) t < d := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hu]
    linarith only [hU.trans (min_le_left _ _), hd₀]
  have hb := hmod (t + u) (show t + u ∈ Icc (-2 : ℝ) 2 from ⟨by linarith, by linarith⟩)
    t (show t ∈ Icc (-2 : ℝ) 2 from ⟨by linarith, by linarith⟩) hdist
  rw [Real.dist_eq] at hb
  calc
    _ ≤ u * ε := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb.le) hu.le
    _ = _ := mul_comm _ _

theorem regDouble_midpoint_test (μ : PtNorm 1) (hd : Differentiable ℝ (slopeCost μ))
    (hm : Monotone (deriv (slopeCost μ))) {t u s H : ℝ} (hu : 0 < u) (hs : 0 < s)
    (hH : 0 < H) (hHsq : H ^ 2 = s * u)
    (he : s * regTangent μ t (deriv (slopeCost μ) t) u ≤ H) :
    H / 2 ≤ scaleR μ s (t + u / 2) := by
  apply int_le_scaleR_of_mul_secondDiff_le μ hs _ (half_pos hH)
  have hdisp : (H / 2) ^ 2 / s = u / 4 := by
    apply (div_eq_iff hs.ne').mpr
    nlinarith only [hHsq]
  rw [hdisp]
  have hmono := secondDiff_monotoneOn μ (t + u / 2)
    (show 0 ≤ u / 4 by positivity) (show 0 ≤ u / 2 by positivity)
    (show u / 4 ≤ u / 2 by linarith)
  have hmid : secondDiff μ (t + u / 2) (u / 2) ≤
      regTangent μ t (deriv (slopeCost μ) t) u / 2 := by
    have h := regDouble_support μ hd hm t (t + u / 2)
    rw [secondDiff, regTangent, show t + u / 2 + u / 2 = t + u by ring,
      show t + u / 2 - u / 2 = t by ring]
    have hprod : deriv (slopeCost μ) t * (t + u / 2 - t) =
        deriv (slopeCost μ) t * u / 2 := by ring
    rw [hprod] at h
    linarith only [h]
  have h := mul_le_mul_of_nonneg_left (hmono.trans hmid) hs.le
  linarith only [h, he, mul_div_assoc s (regTangent μ t (deriv (slopeCost μ) t) u) 2]

theorem regDouble_trial_remainder_le (μ : PtNorm 1) {t u : ℝ} :
    regTangent μ t (deriv (slopeCost μ) t) (u / 2) ≤
      regTangent μ t (deriv (slopeCost μ) t) u / 2 := by
  have h := (slopeCost_convexOn μ).2 (mem_univ t) (mem_univ (t + u))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul, show (1 / 2 : ℝ) * t + 1 / 2 * (t + u) = t + u / 2 by ring] at h
  rw [regTangent, regTangent]
  linarith only [h, show deriv (slopeCost μ) t * (u / 2) = deriv (slopeCost μ) t * u / 2 by ring]

theorem regDouble_short_of_scale_lower (μ : PtNorm 1)
    (hd : Differentiable ℝ (slopeCost μ)) (hm : Monotone (deriv (slopeCost μ)))
    {q δ s t u H : ℝ} (hq : 0 < q) (hδ : 0 < δ) (hs : 0 < s) (hu : 0 < u)
    (hH : 0 < H) (hHsq : H ^ 2 = s * u) (hR : q * H ≤ scaleR μ s t)
    (he : H / s ≤ regTangent μ t (deriv (slopeCost μ) t) u / δ) :
    let b := deriv (slopeCost μ)
    b t - b (t - (q ^ 2 / 2) * u) ≤ (4 / (q * δ)) * (b (t + u) - b t) := by
  let b := deriv (slopeCost μ)
  let v := q ^ 2 * u
  have hv : 0 < v := mul_pos (sq_pos_of_pos hq) hu
  obtain ⟨hpos, hroot⟩ := Provider.scaleR_spec μ hs t
  have hdisp : (q * H) ^ 2 / s = v := by
    apply (div_eq_iff hs.ne').mpr
    dsimp [v]
    rw [mul_pow, hHsq]
    ring
  have hbound : s * secondDiff μ t v ≤ q * H := by
    by_contra! h
    have hR' := int_scaleR_le_of_le_mul_secondDiff μ hs t (mul_pos hq hH)
      (by rw [hdisp]; exact h.le)
    have heq := le_antisymm hR' hR
    rw [heq, hdisp] at hroot
    exact h.ne hroot.symm
  have hremainder : regTangent μ t (b t) (-v) ≤ 2 * (q * H / s) := by
    have hsup := regDouble_support μ hd hm t (t + v)
    have h := (le_div_iff₀ hs).mpr (by simpa only [mul_comm s] using hbound)
    rw [secondDiff] at h
    rw [regTangent]
    dsimp only [b]
    rw [show t + -v = t - v by ring, mul_neg]
    rw [add_sub_cancel_left] at hsup
    linarith only [hsup, h]
  obtain ⟨x, hx, hsec⟩ := regDouble_secant μ hd (show t - v < t - v / 2 by linarith)
  have hsup := regDouble_support μ hd hm t (t - v / 2)
  have hsub := mul_le_mul_of_nonneg_right (hm hx.2.le) (show 0 ≤ v / 2 by positivity)
  have hinner : (v / 2) * (b t - b (t - v / 2)) ≤ regTangent μ t (b t) (-v) := by
    rw [regTangent, show t + -v = t - v by ring, mul_neg]
    rw [show t - v / 2 - (t - v) = v / 2 by ring] at hsec
    rw [show t - v / 2 - t = -(v / 2) by ring, mul_neg] at hsup
    dsimp only [b]
    linarith only [hsec, hsup, hsub, show v / 2 * (deriv (slopeCost μ) t -
      deriv (slopeCost μ) (t - v / 2)) =
        deriv (slopeCost μ) t * (v / 2) - deriv (slopeCost μ) (t - v / 2) * (v / 2) by ring,
      show deriv (slopeCost μ) t * v = 2 * (deriv (slopeCost μ) t * (v / 2)) by ring]
  have hforward : regTangent μ t (b t) u ≤ u * (b (t + u) - b t) := by
    obtain ⟨a, ha, heq⟩ := regDouble_secant μ hd (lt_add_of_pos_right t hu)
    rw [add_sub_cancel_left] at heq
    have h := mul_le_mul_of_nonneg_right (hm ha.2.le) hu.le
    dsimp only [b, regTangent]
    linarith only [h, heq, show u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) t) =
      deriv (slopeCost μ) (t + u) * u - deriv (slopeCost μ) t * u by ring]
  have hfinal := calc
    (v / 2) * (b t - b (t - v / 2)) ≤ regTangent μ t (b t) (-v) := hinner
    _ ≤ 2 * (q * H / s) := hremainder
    _ = (2 * q) * (H / s) := by ring
    _ ≤ (2 * q) * (regTangent μ t (b t) u / δ) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ (2 * q) * ((u * (b (t + u) - b t)) / δ) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hforward hδ.le) (by positivity)
  have hcalc := le_of_mul_le_mul_left (hfinal.trans_eq
    (show (2 * q) * (u * (b (t + u) - b t) / δ) =
      v / 2 * (4 / (q * δ) * (b (t + u) - b t)) by
        dsimp [v]
        field_simp [hq.ne', hδ.ne']
        ring)) (half_pos hv)
  simpa only [v, div_mul_eq_mul_div] using hcalc

end FPPLattice
