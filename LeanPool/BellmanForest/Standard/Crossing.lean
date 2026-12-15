/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Uncrossing shortens

Two segments `DE` and `FG` cross properly when each separates the endpoints
of the other strictly. Replacing them by `DF` and `EG` is then strictly
shorter: the crossing point `X` lies on both segments, and `D`, `X`, `F` are
not aligned.
-/

@[expose] public section


namespace BellmanForest

/-- Twice the signed area of the triangle `first second third`. -/
noncomputable def orient (first second third : ℂ) : ℝ :=
  (second - first).re * (third - first).im - (second - first).im * (third - first).re

/-- The segments `DE` and `FG` cross at a point interior to both. -/
def ProperCross (D E F G : ℂ) : Prop :=
  orient D E F * orient D E G < 0 ∧ orient F G D * orient F G E < 0

theorem ratio_mem_Ioo {first second : ℝ} (opposite : first * second < 0) :
    0 < first / (first - second) ∧ first / (first - second) < 1 := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul opposite.ne) with negative | positive
  · have : 0 < second := by nlinarith
    have below : first - second < 0 := by linarith
    exact ⟨div_pos_of_neg_of_neg negative below, (div_lt_one_of_neg below).mpr (by linarith)⟩
  · have : second < 0 := by nlinarith
    have above : 0 < first - second := by linarith
    exact ⟨div_pos positive above, (div_lt_one above).mpr (by linarith)⟩

theorem ProperCross.dist_lt {D E F G : ℂ} (cross : ProperCross D E F G) :
    dist D F + dist E G < dist D E + dist F G := by
  obtain ⟨first_sides, second_sides⟩ := cross
  set along := orient F G D / (orient F G D - orient F G E) with along_def
  set across := orient D E F / (orient D E F - orient D E G) with across_def
  obtain ⟨along_pos, along_lt⟩ := ratio_mem_Ioo second_sides
  obtain ⟨across_pos, across_lt⟩ := ratio_mem_Ioo first_sides
  rw [← along_def] at along_pos along_lt
  rw [← across_def] at across_pos across_lt
  clear_value along across
  have along_ne : orient F G D - orient F G E ≠ 0 := by
    intro zero; rw [sub_eq_zero.mp zero] at second_sides; nlinarith
  have across_ne : orient D E F - orient D E G ≠ 0 := by
    intro zero; rw [sub_eq_zero.mp zero] at first_sides; nlinarith
  set X := AffineMap.lineMap D E along with X_def
  have meets : X = AffineMap.lineMap F G across := by
    rw [X_def, along_def, across_def]
    simp only [AffineMap.lineMap_apply_module']
    apply Complex.ext <;>
    · simp only [orient, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        Complex.sub_re, Complex.sub_im, smul_eq_mul] at along_ne across_ne ⊢
      field_simp
      ring
  have on_first : Wbtw ℝ D X E := ⟨along, ⟨along_pos.le, along_lt.le⟩, rfl⟩
  have on_second : Wbtw ℝ F X G := meets ▸ ⟨across, ⟨across_pos.le, across_lt.le⟩, rfl⟩
  have not_aligned : ¬ Wbtw ℝ D X F := by
    rintro ⟨ratio, _, aligned⟩
    have scaled : along * orient D E F = 0 := by
      have re := congrArg Complex.re aligned
      have im := congrArg Complex.im aligned
      simp only [X_def, AffineMap.lineMap_apply_module', Complex.add_re, Complex.add_im,
        Complex.smul_re, Complex.smul_im, Complex.sub_re, Complex.sub_im, smul_eq_mul] at re im
      simp only [orient, Complex.sub_re, Complex.sub_im]
      linear_combination (F.re - D.re) * im - (F.im - D.im) * re
    rcases mul_eq_zero.mp scaled with zero | zero
    · exact along_pos.ne' zero
    · rw [zero, zero_mul] at first_sides; exact lt_irrefl _ first_sides
  have strict : dist D F < dist D X + dist X F := by
    rcases (dist_triangle D X F).lt_or_eq with less | equal
    · exact less
    · exact absurd (dist_add_dist_eq_iff.mp equal.symm) not_aligned
  have loose := dist_triangle E X G
  have first_split := on_first.dist_add_dist
  have second_split := on_second.dist_add_dist
  rw [dist_comm X F] at strict
  rw [dist_comm E X] at loose
  linarith

end BellmanForest
