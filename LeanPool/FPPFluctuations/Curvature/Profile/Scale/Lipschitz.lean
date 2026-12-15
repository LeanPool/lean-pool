/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Chart
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local Lipschitz control of the perspective of the tangent remainder (pl:2446–2450). -/

public section

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

private theorem abs_regTangent_sub_le (μ : PtNorm 1) (hd : Differentiable ℝ (slopeCost μ))
    (t : ℝ) {v x y : ℝ} (hx : |x| ≤ v) (hy : |y| ≤ v) :
    |regTangent μ t (deriv (slopeCost μ) t) x -
        regTangent μ t (deriv (slopeCost μ) t) y| ≤
      (deriv (slopeCost μ) (t + v) - deriv (slopeCost μ) (t - v)) * |x - y| := by
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact this hy hx (le_of_not_ge hxy)
  let b := deriv (slopeCost μ)
  have hb : Monotone b := by
    intro x y hxy
    exact (slopeCost_convexOn μ).monotoneOn_deriv (fun z _ => hd z) (mem_univ _) (mem_univ _) hxy
  have hv : 0 ≤ v := (abs_nonneg x).trans hx
  have h₁ := reg_deriv_supporting_slope μ (hd (t + y)) (t + x)
  have h₂ := reg_deriv_supporting_slope μ (hd (t + x)) (t + y)
  rw [show t + x - (t + y) = x - y by ring] at h₁
  rw [show t + y - (t + x) = -(x - y) by ring] at h₂
  have hr : (b (t + x) - b t) * (x - y) ≤ (b (t + v) - b (t - v)) * (x - y) :=
    mul_le_mul_of_nonneg_right
      (sub_le_sub (hb (by linarith only [(abs_le.mp hx).2])) (hb (by linarith only [hv])))
      (sub_nonneg.mpr hxy)
  have hl : (b t - b (t + y)) * (x - y) ≤ (b (t + v) - b (t - v)) * (x - y) :=
    mul_le_mul_of_nonneg_right
      (sub_le_sub (hb (by linarith only [hv])) (hb (by linarith only [(abs_le.mp hy).1])))
      (sub_nonneg.mpr hxy)
  change slopeCost μ (t + y) + b (t + y) * (x - y) ≤ slopeCost μ (t + x) at h₁
  change slopeCost μ (t + x) + b (t + x) * -(x - y) ≤ slopeCost μ (t + y) at h₂
  rw [abs_of_nonneg (sub_nonneg.mpr hxy), abs_le]
  change _ ≤ (slopeCost μ (t + x) - slopeCost μ t - b t * x) -
    (slopeCost μ (t + y) - slopeCost μ t - b t * y) ∧ _
  constructor
  · change -((b (t + v) - b (t - v)) * (x - y)) ≤ _
    linarith only [h₁, hl]
  · change (slopeCost μ (t + x) - slopeCost μ t - b t * x) -
      (slopeCost μ (t + y) - slopeCost μ t - b t * y) ≤
        (b (t + v) - b (t - v)) * (x - y)
    linarith only [h₂, hr]

/-- g:lip (pl:2446–2450). -/
theorem profileK_lipschitz_of_useful_of_inputs
    (h_slopeCost_deriv_adjacent_doubling_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    Differentiable ℝ (slopeCost μ) ∧ Continuous (deriv (slopeCost μ)) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t u : ℝ, 0 < u → -(3 / 2 : ℝ) ≤ t - u → t + u ≤ 3 / 2 →
      0 < deriv (slopeCost μ) t - deriv (slopeCost μ) (t - u) ∧
      0 < deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) t ∧
      deriv (slopeCost μ) t - deriv (slopeCost μ) (t - u) ≤
        C * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) t) ∧
      deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) t ≤
        C * (deriv (slopeCost μ) t - deriv (slopeCost μ) (t - u)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s B : ℝ, 1 ≤ s → 1 ≤ B →
      B * scaleU μ s t ≤ c₀ → ∀ a : ℝ, 0 < a → a < 1 / 10 → ∀ l y l' y' : ℝ,
      s / 2 ≤ l → l ≤ 5 * s → |y| ≤ C₀ * B * scaleW μ s t →
      |l' - l| ≤ a * s → |y' - y| ≤ a * B * scaleW μ s t →
      |profileK μ t l' y' - profileK μ t l y| ≤ C * a * profileE μ t s B := by
  obtain ⟨hd, _, K, hK, hadj⟩ := h_slopeCost_deriv_adjacent_doubling_of_useful F hU P hP μ hμ
  obtain ⟨_, q, k, _, A, _, _, hk, _, hA, hchart⟩ :=
    profileScale_secondDiff_bounds_of_adjacent μ hd hK hadj
  let M := 4 * (C₀ + 1)
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hMpos := zero_lt_one.trans_le hM
  let D := A * M ^ q / k
  have hD : 0 < D := by positivity
  refine ⟨(1 / 16) / M, (1 + 2 * M) * D, by positivity, by positivity, ?_⟩
  intro t ht s B hs hB hsmall a ha ha' l y l' y' hl _ hy hl' hy'
  have hspos := zero_lt_one.trans_le hs
  let w := B * scaleU μ s t
  have hw : 0 < w := mul_pos (zero_lt_one.trans_le hB) (scaleU_pos μ hspos t)
  have hv : 0 < M * w := mul_pos hMpos hw
  have hvU : M * w ≤ 1 / 16 := by
    have := (le_div_iff₀ hMpos).mp hsmall
    simpa only [mul_comm M] using this
  have hwv : w ≤ M * w := le_mul_of_one_le_left hw.le hM
  have hsw : B * scaleW μ s t = s * w := by
    change B * scaleR μ s t ^ 2 = s * (B * (scaleR μ s t ^ 2 / s))
    field_simp
  have hls : (2 / 5) * s ≤ l := by linarith only [hl, hspos]
  have hls' : (2 / 5) * s ≤ l' := by
    have h := (abs_le.mp hl').1
    nlinarith only [h, hl, mul_pos (sub_pos.mpr ha') hspos]
  have hlpos : 0 < l := (by positivity : 0 < (2 / 5) * s).trans_le hls
  have hlpos' : 0 < l' := (by positivity : 0 < (2 / 5) * s).trans_le hls'
  have hy₀ : |y| ≤ (C₀ + 1) * (s * w) := by
    have hh : |y| ≤ C₀ * (s * w) := by simpa only [mul_assoc, hsw] using hy
    linarith only [hh, mul_pos hspos hw]
  have hy₁ : |y'| ≤ (C₀ + 1) * (s * w) := by
    have h := calc
      |y'| = |(y' - y) + y| := by rw [sub_add_cancel]
      _ ≤ |y' - y| + |y| := abs_add_le _ _
      _ ≤ a * (s * w) + C₀ * (s * w) := by
        simpa only [mul_assoc, hsw] using add_le_add hy' hy
    nlinarith only [h, mul_nonneg (show 0 ≤ 1 - a by linarith only [ha']) (mul_nonneg hspos.le
      hw.le)]
  let x := y / l
  let x' := y' / l'
  have hslope {z d : ℝ} (hdpos : 0 < d) (hds : (2 / 5) * s ≤ d)
      (hz : |z| ≤ (C₀ + 1) * (s * w)) : |z / d| ≤ M * w := by
    rw [abs_div, abs_of_pos hdpos, div_le_iff₀ hdpos]
    refine hz.trans ?_
    have h := mul_le_mul_of_nonneg_left hds hv.le
    dsimp [M] at h ⊢
    nlinarith only [h, mul_nonneg (by linarith only [hC₀] : 0 ≤ C₀ + 1) (mul_nonneg hspos.le hw.le)]
  have hx : |x| ≤ M * w := hslope hlpos hls hy₀
  have hx' : |x'| ≤ M * w := hslope hlpos' hls' hy₁
  let b := deriv (slopeCost μ)
  let m := b (t + M * w) - b (t - M * w)
  let e := regTangent μ t (b t)
  have ht' : |t| ≤ 11 / 8 := ht.trans (by norm_num)
  have hm₀ := ((hchart t ht').1 _ hv hvU).2.2.2.2.2.1
  have hmnon : 0 ≤ m := sub_nonneg.mpr
    ((slopeCost_convexOn μ).monotoneOn_deriv (fun z _ => hd z) (mem_univ _) (mem_univ _)
      (by linarith only [hv] : t - M * w ≤ t + M * w))
  have hm₁ := ((hchart t ht').2 w (M * w) hw hwv hvU).2
  rw [mul_div_cancel_right₀ _ hw.ne'] at hm₁
  have hm : m * w ≤ D * secondDiff μ t w := by
    change k * (M * w * m) ≤ _ at hm₀
    rw [div_mul_eq_mul_div, le_div_iff₀ hk]
    have h := hm₀.trans hm₁
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hM) (mul_nonneg hk.le (mul_nonneg hw.le hmnon))]
  have he : |e x' - e x| ≤ m * |x' - x| := abs_regTangent_sub_le μ hd t hx' hx
  have hex : |e x| ≤ m * |x| := by
    have h := abs_regTangent_sub_le μ hd t hx (show |(0 : ℝ)| ≤ M * w by simpa only [abs_zero]
      using hv.le)
    simpa [e, b, regTangent] using h
  have hdiff : l' * |x' - x| ≤ a * (s * w) + (a * s) * (M * w) := by
    rw [← abs_of_pos hlpos', ← abs_mul]
    have hh : l' * (x' - x) = (y' - y) - (l' - l) * x := by
      dsimp [x', x]
      field_simp
      ring
    rw [hh]
    refine (show |(y' - y) - (l' - l) * x| ≤ |y' - y| + |(l' - l) * x| by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (y' - y) (-((l' - l) * x))).trans ?_
    rw [abs_mul]
    exact add_le_add (by simpa only [mul_assoc, hsw] using hy')
      (mul_le_mul hl' hx (abs_nonneg _) (mul_nonneg ha.le hspos.le))
  change |l' * e x' - l * e x| ≤ _
  rw [show l' * e x' - l * e x = l' * (e x' - e x) + (l' - l) * e x by ring]
  calc
    _ ≤ l' * |e x' - e x| + |l' - l| * |e x| := by
      simpa only [abs_mul, abs_of_pos hlpos'] using abs_add_le (l' * (e x' - e x)) ((l' - l) * e x)
    _ ≤ l' * (m * |x' - x|) + (a * s) * (m * (M * w)) :=
      add_le_add (mul_le_mul_of_nonneg_left he hlpos'.le)
        (mul_le_mul hl' (hex.trans (mul_le_mul_of_nonneg_left hx hmnon))
          (abs_nonneg _) (mul_nonneg ha.le hspos.le))
    _ = m * (l' * |x' - x|) + (a * s) * (m * (M * w)) := by ring
    _ ≤ m * (a * (s * w) + (a * s) * (M * w)) + (a * s) * (m * (M * w)) :=
      add_le_add (mul_le_mul_of_nonneg_left hdiff hmnon) le_rfl
    _ = ((1 + 2 * M) * a * s) * (m * w) := by ring
    _ ≤ ((1 + 2 * M) * a * s) * (D * secondDiff μ t w) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = (1 + 2 * M) * D * a * profileE μ t s B := by
       unfold profileE
       change _ = _ * (s * secondDiff μ t w)
       ring

end FPPCurvature
