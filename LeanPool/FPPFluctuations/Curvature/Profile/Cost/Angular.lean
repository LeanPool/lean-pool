/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Lattice.ScCell.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Linear coercivity of the profile at slopes bounded away from its tangent. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- A tangent remainder at a contraction along a ray is bounded by the contracted remainder. -/
theorem profileCost_regTangent_contract (μ : PtNorm 1) (t b x : ℝ) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    regTangent μ t b (a * x) ≤ a * regTangent μ t b x := by
  have hc := (slopeCost_convexOn μ).2 (mem_univ (t + x)) (mem_univ t)
    ha (sub_nonneg.mpr ha') (by ring)
  simp only [smul_eq_mul, show a * (t + x) + (1 - a) * t = t + a * x by ring] at hc
  unfold regTangent
  linarith only [hc]

theorem profileCost_K_nonneg (μ : PtNorm 1) {t l : ℝ}
    (hd : DifferentiableAt ℝ (slopeCost μ) t) (hl : 0 ≤ l) (y : ℝ) :
    0 ≤ profileK μ t l y := by
  have h := reg_deriv_supporting_slope μ hd (t + y / l)
  rw [add_sub_cancel_left] at h
  exact mul_nonneg hl (by unfold regTangent; linarith only [h])

/-- Local two-sided tangent comparison and strict convexity give a uniform angular gap. -/
theorem profileCost_K_far_norm_lower (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) {u c : ℝ}
    (hu : 0 < u) (hc : 0 < c)
    (hcompare : ∀ t : ℝ, |t| ≤ 5 / 4 →
      c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) u ∧
      c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) (-u)) :
    ∃ k : ℝ, 0 < k ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ x y : Vertex 1,
      0 < ((y - x).1 : ℝ) → u * ((y - x).1 : ℝ) ≤ |lineOffset t 0 (y - x)| →
      k * ‖point y - point x‖ ≤ profileK μ t ((y - x).1 : ℝ) (lineOffset t 0 (y - x)) := by
  obtain ⟨m, hm, hm'⟩ := exists_le_secondDiff_of_strictConvex μ hS (5 / 4) u hu
  let k := c * m / (u + 9 / 4)
  refine ⟨k, by dsimp [k]; positivity, ?_⟩
  intro t ht x y hl hw
  let l := ((y - x).1 : ℝ)
  let w := lineOffset t 0 (y - x)
  let v := w / l
  let f := regTangent μ t (deriv (slopeCost μ) t)
  have hv : u ≤ |v| := by
    change u * l ≤ |w| at hw
    rw [show v = w / l from rfl, abs_div, abs_of_pos hl]
    exact (le_div_iff₀ hl).mpr hw
  have hv₀ := hu.trans_le hv
  have hα : 0 ≤ u / |v| := div_nonneg hu.le hv₀.le
  have hα₁ : u / |v| ≤ 1 := (div_le_one hv₀).mpr hv
  have hbase : c * m ≤ f (u / |v| * v) := by
    have hh := mul_le_mul_of_nonneg_left (hm' t ht) hc.le
    rcases le_or_gt 0 v with h | h
    · have he : u / |v| * v = u := by rw [abs_of_nonneg h, div_mul_cancel₀ _ (abs_pos.mp hv₀)]
      rw [he]
      exact hh.trans (hcompare t ht).1
    · have he : u / |v| * v = -u := by rw [abs_of_neg h]; field_simp [h.ne]
      rw [he]
      exact hh.trans (hcompare t ht).2
  have hcon := profileCost_regTangent_contract μ t (deriv (slopeCost μ) t) v hα hα₁
  change f (u / |v| * v) ≤ u / |v| * f v at hcon
  have hmul := (le_div_iff₀ hv₀).mp (show c * m ≤ (u * f v) / |v| by
    rw [mul_div_right_comm]; exact hbase.trans hcon)
  have hkw : c * m * |w| ≤ u * profileK μ t l w := by
    have hratio : |v| = |w| / l := by
      change |w / l| = _
      rw [abs_div, abs_of_pos hl]
    rw [hratio] at hmul
    have hmul' := (div_le_iff₀ hl).mp (show c * m * |w| / l ≤ u * f v by
      rwa [mul_div_assoc])
    change c * m * |w| ≤ u * (l * f v)
    linarith only [hmul']
  have hN : ‖point y - point x‖ ≤ (1 + 5 / 4) * l + |w| := by
    have hp := reg_vtx_norm_sub_le x.1 y.1 (x.2 0) (y.2 0)
    rw [scCell_vtx_self, scCell_vtx_self] at hp
    have hle : |((y.2 0 : ℝ) - x.2 0)| ≤ |w| + 5 / 4 * l := by
      have ha := abs_add_le w (t * l)
      have he : w + t * l = (y.2 0 : ℝ) - x.2 0 := by
        simp only [w, l, lineOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
        ring
      rw [he, abs_mul, abs_of_pos hl] at ha
      exact ha.trans (add_le_add_right (mul_le_mul_of_nonneg_right ht hl.le) _)
    have htime : (y.1 : ℝ) - x.1 = l := by simp only [l, Prod.fst_sub, Int.cast_sub]
    rw [htime, abs_of_pos hl] at hp
    linarith only [hp, hle]
  have hmulN : u * ‖point y - point x‖ ≤ (u + 9 / 4) * |w| := calc
    _ ≤ u * ((1 + 5 / 4) * l + |w|) := mul_le_mul_of_nonneg_left hN hu.le
    _ = (9 / 4) * (u * l) + u * |w| := by ring
    _ ≤ (u + 9 / 4) * |w| := by
      have hh := mul_le_mul_of_nonneg_left hw (show (0 : ℝ) ≤ 9 / 4 by norm_num)
      linarith only [hh]
  change k * ‖point y - point x‖ ≤ profileK μ t l w
  have hk : 0 < k := by dsimp [k]; positivity
  apply le_of_mul_le_mul_left _ hu
  calc
    u * (k * ‖point y - point x‖) = k * (u * ‖point y - point x‖) := by ring
    _ ≤ k * ((u + 9 / 4) * |w|) := mul_le_mul_of_nonneg_left hmulN hk.le
    _ = c * m * |w| := by dsimp [k]; field_simp
    _ ≤ u * profileK μ t l w := hkw

end FPPCurvature
