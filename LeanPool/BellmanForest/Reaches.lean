/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.List.InsertIdx
public import Mathlib.Tactic.Linarith

/-!
# Visits met in order

`Reaches meets start length visits`: a plan meets each visit at a time of its
own, in the order of the list, between `start` and `length`.
-/

@[expose] public section


namespace BellmanForest

/-- The visits are met in order, the first after `start`, the last by `length`. -/
def Reaches {α : Type*} (meets : α → ℝ → Prop) (start length : ℝ) : List α → Prop
  | [] => start ≤ length
  | visit :: rest => ∃ time, start ≤ time ∧ meets visit time ∧ Reaches meets time length rest

/-- A vector of the disc of radius `scale` pairs with `z` to at most
`scale · ‖z‖`. -/
theorem pairing_le_norm {sx sy scale : ℝ} (nonneg : 0 ≤ scale)
    (inside : sx * sx + sy * sy ≤ scale * scale) (z : ℂ) :
    sx * z.re + sy * z.im ≤ scale * ‖z‖ := by
  have norm_sq : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have bound_nonneg : 0 ≤ scale * ‖z‖ := mul_nonneg nonneg (norm_nonneg z)
  have squares : (sx * z.re + sy * z.im) ^ 2 ≤ (scale * ‖z‖) ^ 2 := by
    nlinarith [sq_nonneg (sx * z.im - sy * z.re), mul_self_nonneg z.re, mul_self_nonneg z.im,
      mul_le_mul_of_nonneg_right inside (add_nonneg (mul_self_nonneg z.re) (mul_self_nonneg z.im))]
  exact (abs_le_of_sq_le_sq squares bound_nonneg).trans' (le_abs_self _)

/-- A visit met at `time` fits somewhere in a sequence met in order. -/
theorem reaches_insert {α : Type*} {meets : α → ℝ → Prop} (item : α) (time : ℝ)
    (met : meets item time) :
    ∀ (visits : List α) (start length : ℝ), Reaches meets start length visits →
      start ≤ time → time ≤ length →
      ∃ position ≤ visits.length, Reaches meets start length (visits.insertIdx position item) := by
  intro visits
  induction visits with
  | nil =>
    intro start length _ after within
    exact ⟨0, le_rfl, time, after, met, within⟩
  | cons visit rest previous =>
    intro start length reaches after within
    obtain ⟨visit_time, visit_after, visit_met, onwards⟩ := reaches
    rcases le_or_gt time visit_time with earlier | later
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [List.insertIdx_zero]
      exact ⟨time, after, met, visit_time, earlier, visit_met, onwards⟩
    · obtain ⟨position, fits, inserted⟩ :=
        previous visit_time length onwards later.le within
      refine ⟨position + 1, by simp [fits], ?_⟩
      rw [List.insertIdx_succ_cons]
      exact ⟨visit_time, visit_after, visit_met, inserted⟩

end BellmanForest
