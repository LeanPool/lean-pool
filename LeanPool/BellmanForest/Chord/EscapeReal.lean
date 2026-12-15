/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

import Mathlib.Tactic.IntervalCases
public import LeanPool.BellmanForest.Chord.PartialSums

/-!
# Escaping a whole rotation, for any real heading

The forest is `⟨W_e, z⟩ < level_e` for the base and the two sides, with
`W_e = 2 ℓ_e n_e`: `(0, -2)`, `(2h, 1)`, `(-2h, 1)` and levels `0, h, h`.
These vectors cancel and the levels add up to `2h`. A plan escaping from every
start with heading `u` therefore meets, for each edge, a point `q_e` with
`Σ_e ⟨W_e, u q_e⟩ ≥ 2h`: otherwise the three slacks have a positive sum, and a
translation keeps the whole plan strictly inside.

Same argument as `escape_contacts`, without its rational headings and its
slightly smaller forest.
-/

@[expose] public section


open Real

noncomputable section

namespace BellmanForest.Chord

/-- `2 ℓ_e n_e` for the base, the right side and the left side. -/
def edgeNormal : ℕ → ℂ
  | 0 => ⟨0, -2⟩
  | 1 => ⟨2 * height, 1⟩
  | _ => ⟨-2 * height, 1⟩

/-- The forest is strictly inside when `⟨W_e, z⟩ < edgeLevel e` for every edge. -/
def edgeLevel : ℕ → ℝ
  | 0 => 0
  | _ => height

theorem pair_add (vector first second : ℂ) :
    pair vector (first + second) = pair vector first + pair vector second := by
  simp only [pair, Complex.add_re, Complex.add_im]
  ring

theorem mem_openForest_of_pair {z : ℂ} (base : pair (edgeNormal 0) z < edgeLevel 0)
    (right : pair (edgeNormal 1) z < edgeLevel 1) (left : pair (edgeNormal 2) z < edgeLevel 2) :
    z ∈ openForest := by
  simp only [pair, edgeNormal, edgeLevel] at base right left
  refine ⟨by linarith, ?_⟩
  rcases abs_cases z.re with ⟨absolute, _⟩ | ⟨absolute, _⟩ <;> rw [absolute] <;> linarith

/-- A plan escaping from every start with heading `heading` meets, for each
edge, a point `q_e` with `Σ_e ⟨W_e, heading · q_e⟩ ≥ 2h`. -/
theorem escape_contacts_real {γ : ℝ → ℂ} (continuous : Continuous γ) (origin : γ 0 = 0)
    {length : ℝ} (escapes : Escapes γ length) {heading : ℂ} (unit : ‖heading‖ = 1) :
    ∃ times : ℕ → ℝ, (∀ edge, times edge ∈ Set.Icc 0 length) ∧
      2 * height ≤ ∑ edge ∈ Finset.range 3, pair (edgeNormal edge) (heading * γ (times edge)) := by
  have zero_mem : (0 : ℂ) ∈ forest := by
    refine ⟨le_rfl, ?_⟩
    simp [height_pos.le]
  obtain ⟨_, ⟨after_start, before_end⟩, _⟩ := escapes 0 zero_mem 1 (by simp)
  have nonneg : 0 ≤ length := after_start.trans before_end
  have nonempty : (Set.Icc 0 length).Nonempty := Set.nonempty_Icc.mpr nonneg
  have maxima : ∀ edge : ℕ, ∃ time ∈ Set.Icc 0 length, ∀ other ∈ Set.Icc 0 length,
      pair (edgeNormal edge) (heading * γ other) ≤ pair (edgeNormal edge) (heading * γ time) := by
    intro edge
    have pair_continuous : Continuous fun time => pair (edgeNormal edge) (heading * γ time) := by
      unfold pair
      fun_prop
    obtain ⟨time, within, largest⟩ :=
      isCompact_Icc.exists_isMaxOn nonempty pair_continuous.continuousOn
    exact ⟨time, within, fun other inside => largest inside⟩
  choose times within largest using maxima
  refine ⟨times, within, ?_⟩
  by_contra small
  push Not at small
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at small
  set best := fun edge => pair (edgeNormal edge) (heading * γ (times edge)) with best_def
  set slack := fun edge => edgeLevel edge - best edge with slack_def
  set margin := (slack 0 + slack 1 + slack 2) / 3 with margin_def
  have margin_pos : 0 < margin := by
    simp only [margin_def, slack_def, best_def, edgeLevel]
    linarith
  have height_ne : height ≠ 0 := height_pos.ne'
  set start_im := (margin - slack 0) / 2 with start_im_def
  set start : ℂ := ⟨(slack 1 - margin - start_im) / (2 * height), start_im⟩ with start_def
  have start_pair : ∀ edge < 3, pair (edgeNormal edge) start = slack edge - margin := by
    intro edge small_edge
    interval_cases edge <;>
      simp only [pair, edgeNormal, start_def, start_im_def, margin_def] <;>
      field_simp <;> ring
  have inside : ∀ time ∈ Set.Icc 0 length, start + heading * γ time ∈ openForest := by
    intro time within_time
    have strictly : ∀ edge < 3,
        pair (edgeNormal edge) (start + heading * γ time) < edgeLevel edge := by
      intro edge small_edge
      rw [pair_add, start_pair edge small_edge]
      have bound := largest edge time within_time
      simp only [slack_def, best_def] at bound ⊢
      linarith
    exact mem_openForest_of_pair (strictly 0 (by norm_num)) (strictly 1 (by norm_num))
      (strictly 2 (by norm_num))
  have start_open := inside 0 ⟨le_rfl, nonneg⟩
  rw [origin, mul_zero, add_zero] at start_open
  obtain ⟨time, within_time, outside⟩ :=
    escapes start ⟨start_open.1.le, start_open.2.le⟩ heading unit
  exact outside (inside time within_time)

end BellmanForest.Chord
