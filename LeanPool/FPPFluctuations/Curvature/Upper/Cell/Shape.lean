/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Convex.Defs
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Reduced
import LeanPool.FPPFluctuations.Lattice.Convex.Secant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Upper bounds for centered shape costs on rounded chaining steps (pl:931–933). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem upperCell_secant_gap (μ : PtNorm 1) {n w Q t b : ℝ}
    (hn : 0 < n) (hw : 0 < w) (hQ : 0 < Q) (heq : n * secondDiff μ t (w / n) = Q)
    (hb : b = symmSecant μ t (w / n) ∨ ∀ s : ℝ, slopeCost μ t + b * (s - t) ≤ slopeCost μ s)
    (hp : |symmSecant μ t (w / n)| + Q / w ≤ μ.val (pt2 0 1)) :
    |b| ≤ μ.val (pt2 0 1) ∧ |symmSecant μ t (w / n) - b| ≤ Q / w := by
  have hratio : secondDiff μ t (w / n) / (w / n) = Q / w := by
    rw [div_div_eq_mul_div, mul_comm _ n, heq]
  have hgap : |symmSecant μ t (w / n) - b| ≤ Q / w := by
    rcases hb with rfl | hb
    · rw [sub_self, abs_zero]
      exact div_nonneg hQ.le hw.le
    · rw [← hratio]
      exact abs_symmSecant_sub_le μ (div_pos hw hn) hb
  refine ⟨?_, hgap⟩
  have hh := abs_sub (symmSecant μ t (w / n)) (symmSecant μ t (w / n) - b)
  rw [sub_sub_cancel] at hh
  linarith only [hh, hgap, hp]

private theorem upperCell_reduced_shape (μ : PtNorm 1) {n w Q t b s y : ℝ}
    (hn : 0 < n) (hw : 0 < w) (hQ : 0 < Q) (heq : n * secondDiff μ t (w / n) = Q)
    (hs : 0 < s) (hy : |y| ≤ s / n) (hgap : |symmSecant μ t (w / n) - b| ≤ Q / w) :
    s * (slopeCost μ (t + w * y / s) - slopeCost μ t) - b * (w * y) ≤ 2 * Q * |y| := by
  let u := w / n
  let p := symmSecant μ t u
  let m := n * y / s
  have hu : 0 < u := div_pos hw hn
  have hd : secondDiff μ t u = Q / n := (eq_div_iff hn.ne').2 (by simpa only [mul_comm] using heq)
  have hd₀ : 0 < secondDiff μ t u := hd ▸ div_pos hQ hn
  have hm : |m| ≤ 1 := by
    dsimp only [m]
    rw [abs_div, abs_mul, abs_of_pos hn, abs_of_pos hs, div_le_one hs]
    have hh := (le_div_iff₀ hn).1 hy
    simpa only [mul_comm] using hh
  have hc := (le_abs_self (reducedSlopeCost μ t u m)).trans
    ((reducedSlopeCost_bounds μ hu hd₀).2.2.2.1 m hm)
  rw [reducedSlopeCost, div_le_iff₀ hd₀] at hc
  change slopeCost μ (t + u * m) - slopeCost μ t - p * (u * m) ≤ |m| * secondDiff μ t u at hc
  have hum : u * m = w * y / s := by dsimp only [u, m]; field_simp
  have hh := mul_le_mul_of_nonneg_left hc hs.le
  have hrhs : s * (|m| * secondDiff μ t u) = Q * |y| := by
    rw [hd]
    dsimp only [m]
    rw [abs_div, abs_mul, abs_of_pos hn, abs_of_pos hs]
    field_simp
  rw [hum, hrhs] at hh
  have hgap' := calc
    (p - b) * (w * y) ≤ |(p - b) * (w * y)| := le_abs_self _
    _ = |p - b| * (w * |y|) := by rw [abs_mul, abs_mul, abs_of_pos hw]
    _ ≤ (Q / w) * (w * |y|) := mul_le_mul_of_nonneg_right hgap (by positivity)
    _ = Q * |y| := by field_simp
  calc
    _ = s * (slopeCost μ (t + w * y / s) - slopeCost μ t - p * (w * y / s)) +
        (p - b) * (w * y) := by field_simp; ring
    _ ≤ _ := by linarith only [hh, hgap']

theorem upperCell_rounded_shape (μ : PtNorm 1) {n w Q t b s k y : ℝ}
    (hn : 0 < n) (hw : 0 < w) (hQ : 0 < Q) (heq : n * secondDiff μ t (w / n) = Q)
    (hs : 0 < s) (hy : |y| ≤ s / n) (hr : |k - t * s - w * y| ≤ 3)
    (hb : |b| ≤ μ.val (pt2 0 1)) (hgap : |symmSecant μ t (w / n) - b| ≤ Q / w) :
    s * slopeCost μ (k / s) - (s * slopeCost μ t + b * (k - t * s)) ≤
      2 * Q * |y| + 6 * μ.val (pt2 0 1) := by
  let L := μ.val (pt2 0 1)
  let e := k - t * s - w * y
  have hL : 0 ≤ L := apply_nonneg _ _
  have hid : k / s - (t + w * y / s) = e / s := by dsimp only [e]; field_simp; ring
  have hLip := abs_slopeCost_sub_le μ (k / s) (t + w * y / s)
  rw [hid, abs_div, abs_of_pos hs] at hLip
  have hcost : s * (slopeCost μ (k / s) - slopeCost μ (t + w * y / s)) ≤ 3 * L := calc
    _ ≤ s * |slopeCost μ (k / s) - slopeCost μ (t + w * y / s)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hs.le
    _ ≤ s * (L * (|e| / s)) := by
      apply mul_le_mul_of_nonneg_left _ hs.le
      simpa only [mul_comm] using hLip
    _ = L * |e| := by field_simp
    _ ≤ _ := by rw [mul_comm 3 L]; exact mul_le_mul_of_nonneg_left hr hL
  have hb' : -(b * e) ≤ 3 * L := calc
    _ ≤ |b * e| := neg_le_abs _
    _ = |b| * |e| := abs_mul _ _
    _ ≤ _ := by rw [mul_comm 3 L]; exact mul_le_mul hb hr (abs_nonneg _) hL
  have hshape := upperCell_reduced_shape μ hn hw hQ heq hs hy hgap
  dsimp only [e, L] at hcost hb'
  linarith only [hcost, hb', hshape]

end FPPCurvature
