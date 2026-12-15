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
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Bounds
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lower bound for the Jensen gap between two consecutive chord slopes (pl:2553–2558). -/

public section

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

private theorem profileScale_regTangent_le_along_ray (μ : PtNorm 1)
    (hd : Differentiable ℝ (slopeCost μ)) (t x : ℝ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    regTangent μ t (deriv (slopeCost μ) t) (a * x) ≤ regTangent μ t (deriv (slopeCost μ) t) x := by
  have hc := (slopeCost_convexOn μ).2 (mem_univ (t + x)) (mem_univ t)
    ha (sub_nonneg.mpr ha') (by ring)
  simp only [smul_eq_mul, show a * (t + x) + (1 - a) * t = t + a * x by ring] at hc
  have h : regTangent μ t (deriv (slopeCost μ) t) (a * x) ≤
      a * regTangent μ t (deriv (slopeCost μ) t) x := by
    unfold regTangent
    linarith only [hc]
  exact h.trans (mul_le_of_le_one_left (profileScale_regTangent_nonneg μ hd t x) ha')

private theorem chord_average_bounds {t x y l L d : ℝ} (hl : 0 < l) (hL : 2 * l ≤ L)
    (hx : |x - t| ≤ d) (hy : |y - t| ≤ d) :
    let m := (l * x + (L - l) * y) / L
    |m - t| ≤ d ∧ |x - y| / 2 ≤ |x - m| := by
  dsimp only
  have hLpos : 0 < L := by linarith
  have hLl : 0 ≤ L - l := by linarith
  have heq : (l * x + (L - l) * y) / L - t =
      (l * (x - t) + (L - l) * (y - t)) / L := by field_simp; ring
  have hdiff : x - (l * x + (L - l) * y) / L = ((L - l) / L) * (x - y) := by
    field_simp
    ring
  constructor
  · rw [heq, abs_div, abs_of_pos hLpos, div_le_iff₀ hLpos]
    calc
      _ ≤ |l * (x - t)| + |(L - l) * (y - t)| := abs_add_le _ _
      _ ≤ l * d + (L - l) * d := by
        simpa only [abs_mul, abs_of_pos hl, abs_of_nonneg hLl] using
          add_le_add (mul_le_mul_of_nonneg_left hx hl.le) (mul_le_mul_of_nonneg_left hy hLl)
      _ = _ := by ring
  · have hfrac : (1 / 2 : ℝ) ≤ (L - l) / L := (le_div_iff₀ hLpos).mpr (by linarith)
    rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg hLl hLpos.le), div_eq_mul_inv, mul_comm |x - y|]
    norm_num
    exact mul_le_mul_of_nonneg_right hfrac (abs_nonneg _)

/-- g:jensen (pl:2553–2558). -/
theorem slopeCost_jensen_gap_of_useful_of_inputs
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
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (δ C₀ : ℝ) (hδ : 0 < δ) (hC₀ : 1 ≤ C₀) :
    ∃ c₁ c₀ : ℝ, 0 < c₁ ∧ 0 < c₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l l' b a₁ a₂ : ℝ, 1 ≤ l →
      2 * l ≤ l' → l' ≤ 4 * l → 1 ≤ b → b * scaleU μ l t ≤ c₀ →
      δ * b * scaleU μ l t ≤ |a₁ - a₂| → |a₁ - t| ≤ C₀ * b * scaleU μ l t →
      |a₂ - t| ≤ C₀ * b * scaleU μ l t →
      c₁ * profileE μ t l b ≤
        l * slopeCost μ a₁ + (l' - l) * slopeCost μ a₂ -
          l' * slopeCost μ ((l * a₁ + (l' - l) * a₂) / l') := by
  obtain ⟨hd, _, K, hK, hadj⟩ := h_slopeCost_deriv_adjacent_doubling_of_useful F hU P hP μ hμ
  obtain ⟨_, q, k, _, A, _, _, hk, _, hA, hchart⟩ :=
    profileScale_secondDiff_bounds_of_adjacent μ hd hK hadj
  let ε := min 1 (δ / 2)
  have hε : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε₁ : ε ≤ 1 := min_le_left ..
  have hεδ : ε ≤ δ / 2 := min_le_right ..
  let M := C₀ + 1
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hMpos := zero_lt_one.trans_le hM
  let D := A * (M / ε) ^ q
  have hD : 0 < D := by positivity
  refine ⟨k ^ 2 / D, (1 / 16) / M, by positivity, by positivity, ?_⟩
  intro t ht l l' B a₁ a₂ hl hll' _ hB hsmall hsep h₁ h₂
  have hlpos := zero_lt_one.trans_le hl
  have hl'pos : 0 < l' := by linarith
  have hdiff : 0 ≤ l' - l := by linarith
  let w := B * scaleU μ l t
  let v := ε * w
  let R := M * w
  have hw : 0 < w := mul_pos (zero_lt_one.trans_le hB) (scaleU_pos μ hlpos t)
  have hv : 0 < v := mul_pos hε hw
  have hwR : w ≤ R := le_mul_of_one_le_left hw.le hM
  have hvw : v ≤ w := mul_le_of_le_one_left hw.le hε₁
  have hRU : R ≤ 1 / 16 := by
    change M * w ≤ 1 / 16
    exact (mul_comm M w).le.trans ((le_div_iff₀ hMpos).mp hsmall)
  let m := (l * a₁ + (l' - l) * a₂) / l'
  obtain ⟨hmt, ham⟩ := chord_average_bounds hlpos hll'
    (show |a₁ - t| ≤ C₀ * w by simpa only [w, ← mul_assoc] using h₁)
    (show |a₂ - t| ≤ C₀ * w by simpa only [w, ← mul_assoc] using h₂)
  change |m - t| ≤ C₀ * w at hmt
  change |a₁ - a₂| / 2 ≤ |a₁ - m| at ham
  have hvam : v ≤ |a₁ - m| := by
    refine le_trans ?_ ham
    have hεw := mul_le_mul_of_nonneg_right hεδ hw.le
    have hsep' : δ * w ≤ |a₁ - a₂| := by simpa only [w, ← mul_assoc] using hsep
    linarith only [hεw, hsep']
  have hmchart : |m| ≤ 11 / 8 := by
    calc
      |m| = |(m - t) + t| := by rw [sub_add_cancel]
      _ ≤ |m - t| + |t| := abs_add_le _ _
      _ ≤ 11 / 8 := by
        have hR : C₀ * w ≤ R := by dsimp [R, M]; linarith only [hw]
        linarith only [hmt, ht, hR, hRU]
  let g := deriv (slopeCost μ)
  have hg : Monotone g := by
    intro x y hxy
    exact (slopeCost_convexOn μ).monotoneOn_deriv (fun z _ => hd z) (mem_univ _) (mem_univ _) hxy
  have hcontain₁ : m - R ≤ t - w := by
    dsimp [R, M]
    linarith only [(abs_le.mp hmt).2]
  have hcontain₂ : t + w ≤ m + R := by
    dsimp [R, M]
    linarith only [(abs_le.mp hmt).1]
  have hmass : g (t + w) - g (t - w) ≤ g (m + R) - g (m - R) :=
    sub_le_sub (hg hcontain₂) (hg hcontain₁)
  have hmass₀ : 0 ≤ g (m + R) - g (m - R) :=
    sub_nonneg.mpr (hg (by linarith only [hw, hwR]))
  have hcost₁ := ((hchart t (ht.trans (by norm_num))).1 w hw (hwR.trans hRU)).2.2.2.2.2.2
  have hcost₂ := ((hchart m hmchart).1 R (hw.trans_le hwR) hRU).2.2.2.2.2.1
  have hcost₃ := ((hchart m hmchart).2 v R hv (hvw.trans hwR) hRU).2
  have hratio : R / v = M / ε := by dsimp [R, v]; rw [mul_div_mul_right _ _ hw.ne']
  rw [hratio] at hcost₃
  have hcost : k * secondDiff μ t w ≤ D * secondDiff μ m v := by
    calc
      _ ≤ k * (w * (g (t + w) - g (t - w))) := mul_le_mul_of_nonneg_left hcost₁ hk.le
      _ ≤ k * (R * (g (m + R) - g (m - R))) :=
        mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hmass hw.le).trans (mul_le_mul_of_nonneg_right hwR hmass₀))
            hk.le
      _ ≤ secondDiff μ m R := hcost₂
      _ ≤ _ := hcost₃
  have hadj' := (hchart m hmchart).1 v hv (hvw.trans (hwR.trans hRU))
  have hremainder : k * secondDiff μ m v ≤ regTangent μ m (g m) (a₁ - m) := by
    let x := a₁ - m
    have hx : 0 < |x| := hv.trans_le hvam
    have hle := profileScale_regTangent_le_along_ray μ hd m x
      (div_nonneg hv.le hx.le) ((div_le_one hx).mpr hvam)
    rcases le_total 0 x with hx₀ | hx₀
    · have hcancel : (v / |x|) * x = v := by
        rw [abs_of_nonneg hx₀, div_mul_cancel₀ _ (abs_pos.mp hx)]
      rw [hcancel] at hle
      exact hadj'.2.1.trans hle
    · have hcancel : (v / |x|) * x = -v := by
        rw [abs_of_nonpos hx₀, div_neg]
        rw [neg_mul, div_mul_cancel₀ _ (abs_pos.mp hx)]
      rw [hcancel] at hle
      exact hadj'.2.2.2.1.trans hle
  have hbound : k ^ 2 / D * secondDiff μ t w ≤ regTangent μ m (g m) (a₁ - m) := by
    have h : k ^ 2 / D * secondDiff μ t w ≤ k * secondDiff μ m v := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hD]
      calc
        _ = k * (k * secondDiff μ t w) := by ring
        _ ≤ k * (D * secondDiff μ m v) := mul_le_mul_of_nonneg_left hcost hk.le
        _ = _ := by ring
    exact h.trans hremainder
  have heq : l * regTangent μ m (g m) (a₁ - m) + (l' - l) * regTangent μ m (g m) (a₂ - m) =
      l * slopeCost μ a₁ + (l' - l) * slopeCost μ a₂ - l' * slopeCost μ m := by
    have hm : l' * m = l * a₁ + (l' - l) * a₂ := by dsimp [m]; field_simp
    unfold regTangent
    rw [add_sub_cancel, add_sub_cancel]
    linear_combination g m * hm
  rw [← heq]
  calc
    _ = l * (k ^ 2 / D * secondDiff μ t w) := by
       unfold profileE
       change _ * (l * secondDiff μ t w) = _
       ring
    _ ≤ l * regTangent μ m (g m) (a₁ - m) := mul_le_mul_of_nonneg_left hbound hlpos.le
    _ ≤ _ := le_add_of_nonneg_right
      (mul_nonneg hdiff (profileScale_regTangent_nonneg μ hd m (a₂ - m)))

end FPPCurvature
