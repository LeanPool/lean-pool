/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scale and offset identities, and the unit-cell API for linear interpolation. -/

public section

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

/-- The offset increment depends only on the displacement. -/
theorem lineOffset_sub (t h : ℝ) (x y : Vertex 1) :
    lineOffset t h y - lineOffset t h x = lineOffset t 0 (y - x) := by
  change _ = (↑(y.2 0 - x.2 0) : ℝ) - 0 - t * ↑(y.1 - x.1)
  simp only [lineOffset, Int.cast_sub]
  ring

/-- Expand the tangent remainder and cancel the length in its linear term. -/
theorem profileK_eq (μ : PtNorm 1) (t : ℝ) {l : ℝ} (hl : l ≠ 0) (y : ℝ) :
    profileK μ t l y =
      l * (slopeCost μ (t + y / l) - slopeCost μ t) - deriv (slopeCost μ) t * y := by
  unfold profileK regTangent
  field_simp

theorem scaleW_pos (μ : PtNorm 1) {s : ℝ} (hs : 0 < s) (t : ℝ) : 0 < scaleW μ s t :=
  pow_pos (FPPLattice.Provider.scaleR_spec μ hs t).1 2

theorem scaleU_pos (μ : PtNorm 1) {s : ℝ} (hs : 0 < s) (t : ℝ) : 0 < scaleU μ s t :=
  div_pos (scaleW_pos μ hs t) hs

/-- The fluctuation-scale equation in the transverse slope units (pl:2243). -/
theorem mul_secondDiff_scaleU (μ : PtNorm 1) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    s * secondDiff μ t (scaleU μ s t) = scaleR μ s t :=
  (FPPLattice.Provider.scaleR_spec μ hs t).2

/-- The interpolant agrees with the original function at integer sites. -/
theorem linInterp_intCast (f : ℤ → ℝ) (n : ℤ) : linInterp f n = f n := by
  simp [linInterp]

private theorem linInterp_eq_on_cell (f : ℤ → ℝ) (n : ℤ) {x : ℝ}
    (hx : x ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
    linInterp f x = f n + (x - (n : ℝ)) * (f (n + 1) - f n) := by
  rcases hx.2.lt_or_eq with hlt | heq
  · have hn : ⌊x⌋ = n := Int.floor_eq_iff.mpr ⟨hx.1, hlt⟩
    simp only [linInterp, hn]
  · have hcast : x = ((n + 1 : ℤ) : ℝ) := by simpa only [Int.cast_add, Int.cast_one] using heq
    rw [hcast, linInterp_intCast, Int.cast_add, Int.cast_one]
    ring

/-- The affine pieces agree at the ends of the closed unit cells. -/
theorem continuous_linInterp (f : ℤ → ℝ) : Continuous (linInterp f) := by
  have htop : Tendsto (fun n : ℤ => (n : ℝ)) atTop atTop := tendsto_intCast_atTop_atTop
  have hbot : Tendsto (fun n : ℤ => (n : ℝ) + 1) atBot atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [eventually_le_atBot (⌊b⌋ - 1 : ℤ)] with n hn
    have hc : n + 1 ≤ ⌊b⌋ := by omega
    have hc' : (n : ℝ) + 1 ≤ (⌊b⌋ : ℝ) := by exact_mod_cast hc
    exact hc'.trans (Int.floor_le b)
  refine (locallyFinite_Icc_of_tendsto htop hbot).continuous
    (iUnion_Icc_intCast ℝ) (fun _ => isClosed_Icc) ?_
  intro n
  have hAffine : Continuous (fun x : ℝ => f n + (x - (n : ℝ)) * (f (n + 1) - f n)) :=
    continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)
  exact hAffine.continuousOn.congr fun _ hx => linInterp_eq_on_cell f n hx

private theorem abs_linInterp_sub_on_cell (f : ℤ → ℝ) (n : ℤ) {x y : ℝ}
    (hx : x ∈ Icc (n : ℝ) ((n : ℝ) + 1)) (hy : y ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
    |linInterp f x - linInterp f y| = |x - y| * |f (n + 1) - f n| := by
  rw [linInterp_eq_on_cell f n hx, linInterp_eq_on_cell f n hy, ← abs_mul]
  congr 1
  ring

/-- Over at most one unit of distance, only the slopes of the endpoint cells are needed. -/
theorem abs_linInterp_sub_le (f : ℤ → ℝ) {x y : ℝ} (hxy : |x - y| ≤ 1) :
    |linInterp f x - linInterp f y| ≤
      |x - y| * (|f (⌊x⌋ + 1) - f ⌊x⌋| + |f (⌊y⌋ + 1) - f ⌊y⌋|) := by
  wlog hle : x ≤ y
  · rw [abs_sub_comm (linInterp f x), abs_sub_comm x, add_comm]
    exact this f (by rwa [abs_sub_comm y x]) (le_of_not_ge hle)
  have hx : x ∈ Icc (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1) :=
    ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  have hy : y ∈ Icc (⌊y⌋ : ℝ) ((⌊y⌋ : ℝ) + 1) :=
    ⟨Int.floor_le y, (Int.lt_floor_add_one y).le⟩
  have hfloor : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_mono hle
  have hstep : ⌊y⌋ ≤ ⌊x⌋ + 1 := by
    have h := Int.floor_mono (show y ≤ x + 1 by linarith [neg_abs_le (x - y)])
    rwa [Int.floor_add_one] at h
  by_cases heq : ⌊y⌋ = ⌊x⌋
  · rw [heq] at hy ⊢
    rw [abs_linInterp_sub_on_cell f ⌊x⌋ hx hy]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _)
  have hnext : ⌊y⌋ = ⌊x⌋ + 1 := by omega
  have hcast : (⌊y⌋ : ℝ) = (⌊x⌋ : ℝ) + 1 := by exact_mod_cast hnext
  let z : ℝ := ⌊y⌋
  have hleft : z ∈ Icc (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1) := by
    change (⌊y⌋ : ℝ) ∈ _
    rw [hcast]
    exact ⟨by linarith, le_rfl⟩
  have hright : z ∈ Icc (⌊y⌋ : ℝ) ((⌊y⌋ : ℝ) + 1) := ⟨le_rfl, by linarith⟩
  have hxz : x ≤ z := by
    change x ≤ (⌊y⌋ : ℝ)
    rw [hcast]
    exact hx.2
  have hzy : z ≤ y := hy.1
  calc
    |linInterp f x - linInterp f y| ≤
        |linInterp f x - linInterp f z| + |linInterp f z - linInterp f y| := abs_sub_le _ _ _
    _ = |x - z| * |f (⌊x⌋ + 1) - f ⌊x⌋| + |z - y| * |f (⌊y⌋ + 1) - f ⌊y⌋| := by
      rw [abs_linInterp_sub_on_cell f ⌊x⌋ hx hleft, abs_linInterp_sub_on_cell f ⌊y⌋ hright hy]
    _ ≤ _ := by
      rw [mul_add]
      have h₁ : |x - z| ≤ |x - y| := by
        rw [abs_of_nonpos (sub_nonpos.mpr hxz), abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith
      have h₂ : |z - y| ≤ |x - y| := by
        rw [abs_of_nonpos (sub_nonpos.mpr hzy), abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith
      exact add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
        (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))

end FPPCurvature
