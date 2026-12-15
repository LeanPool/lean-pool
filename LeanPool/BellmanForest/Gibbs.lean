/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.BellmanForest.Chord.Between
public import LeanPool.BellmanForest.Chord.Rotation

/-!
# Gibbs' conjecture

A plan that escapes has length at least `2`. The rotation argument
(`far_support_between`) gives a direction whose support times enclose a
support time 160° further on or back. Seen from that direction, turned to
`up`, these are a chord's two ends and its support at 250° or 290°
(`pair_frame_*`); with any support times at 190° and 350°, the six contacts
are met in a good order (`exists_good_order`), and the chord theorem with free
weights (`good_chord_bound`) gives the bound. Gibbs' path escapes with
length `2`, so `bellmanConstant = 2` (`bellmanConstant_eq_two`).
-/

@[expose] public section


open Real Set

noncomputable section

namespace BellmanForest

open Chord

/-- Turns `heading angle` to `up`. -/
def headingFrame (angle : ℝ) : ℂ := ⟨Real.sin angle, Real.cos angle⟩

theorem norm_headingFrame (angle : ℝ) : ‖headingFrame angle‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [headingFrame]
  rw [show Real.sin angle * Real.sin angle + Real.cos angle * Real.cos angle = 1 by
    nlinarith [Real.sin_sq_add_cos_sq angle], Real.sqrt_one]

/-- 100°. -/
def sideTurn : ℝ := 5 * π / 9

theorem cos_sideTurn : Real.cos sideTurn = -sin10 := by
  rw [show sideTurn = π / 18 + π / 2 by unfold sideTurn; ring, Real.cos_add_pi_div_two]
  rfl

theorem sin_sideTurn : Real.sin sideTurn = cos10 := by
  rw [show sideTurn = π / 18 + π / 2 by unfold sideTurn; ring, Real.sin_add_pi_div_two]
  rfl

theorem cos_farTurn : Real.cos farTurn = -(2 * cos10 ^ 2 - 1) := by
  rw [show farTurn = π - 2 * (π / 18) by unfold farTurn; ring, Real.cos_pi_sub,
    Real.cos_two_mul]
  rfl

theorem sin_farTurn : Real.sin farTurn = 2 * sin10 * cos10 := by
  rw [show farTurn = π - 2 * (π / 18) by unfold farTurn; ring, Real.sin_pi_sub,
    Real.sin_two_mul]
  rfl

theorem pair_heading (angle : ℝ) (point : ℂ) :
    pair (heading angle) point = Real.cos angle * point.re + Real.sin angle * point.im := rfl

theorem pair_frame (direction point : ℂ) (angle : ℝ) :
    pair direction (headingFrame angle * point) =
      (direction.re * Real.sin angle + direction.im * Real.cos angle) * point.re +
        (direction.im * Real.sin angle - direction.re * Real.cos angle) * point.im := by
  simp only [pair, headingFrame, Complex.mul_re, Complex.mul_im]
  ring

theorem pair_frame_up (angle : ℝ) (point : ℂ) :
    pair up (headingFrame angle * point) = pair (heading angle) point := by
  rw [pair_frame, pair_heading]
  simp only [Chord.up]
  ring

theorem pair_frame_190 (angle : ℝ) (point : ℂ) :
    pair dir190 (headingFrame angle * point) = pair (heading (angle + sideTurn)) point := by
  rw [pair_frame, pair_heading, Real.cos_add, Real.sin_add, cos_sideTurn, sin_sideTurn]
  simp only [dir190]
  ring

theorem pair_frame_250 (angle : ℝ) (point : ℂ) :
    pair dir250 (headingFrame angle * point) = pair (heading (angle + farTurn)) point := by
  rw [pair_frame, pair_heading, Real.cos_add, Real.sin_add, cos_farTurn, sin_farTurn]
  simp only [dir250]
  ring

theorem pair_frame_290 (angle : ℝ) (point : ℂ) :
    pair dir290 (headingFrame angle * point) = pair (heading (angle - farTurn)) point := by
  rw [pair_frame, pair_heading, Real.cos_sub, Real.sin_sub, cos_farTurn, sin_farTurn]
  simp only [dir290]
  ring

theorem pair_frame_350 (angle : ℝ) (point : ℂ) :
    pair dir350 (headingFrame angle * point) =
      pair (heading (angle + sideTurn + farTurn)) point := by
  rw [pair_frame, pair_heading]
  simp only [Real.cos_add, Real.sin_add, cos_sideTurn, sin_sideTurn, cos_farTurn, sin_farTurn,
    dir350]
  linear_combination (-2 * point.re * Real.sin angle + 2 * point.im * Real.cos angle) * cos10 *
    pythagoras

/-- A support time in direction `heading top`, read in the frame of
`heading angle`. -/
theorem support_of_isTop {γ : ℝ → ℂ} {length angle top time : ℝ} {direction : ℂ}
    (rewrite : ∀ point, pair direction (headingFrame angle * point) = pair (heading top) point)
    (isTop : IsTop γ length top time) :
    ∀ other ∈ Icc 0 length, pair direction (headingFrame angle * γ other) ≤
      pair direction (headingFrame angle * γ time) := by
  intro other within
  rw [rewrite, rewrite]
  exact isTop.2 other within

/-- Support times at the six directions of a chord turned to `up`. -/
theorem chordContacts_of_tops {γ : ℝ → ℂ} {length angle : ℝ}
    {start time190 time250 time290 finish time350 : ℝ}
    (startTop : IsTop γ length angle start) (top190 : IsTop γ length (angle + sideTurn) time190)
    (top250 : IsTop γ length (angle + farTurn) time250)
    (top290 : IsTop γ length (angle - farTurn) time290)
    (finishTop : IsTop γ length angle finish)
    (top350 : IsTop γ length (angle + sideTurn + farTurn) time350) :
    ChordContacts γ (headingFrame angle) length
      ![start, time190, time250, time290, finish, time350] := by
  refine ⟨norm_headingFrame angle, fun index => ?_, fun index => ?_⟩
  · fin_cases index <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
    exacts [startTop.1, top190.1, top250.1, top290.1, finishTop.1, top350.1]
  · fin_cases index <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        directions_zero, directions_one, directions_two, directions_three, directions_four,
        directions_five]
    exacts [support_of_isTop (pair_frame_up angle) startTop,
      support_of_isTop (pair_frame_190 angle) top190,
      support_of_isTop (pair_frame_250 angle) top250,
      support_of_isTop (pair_frame_290 angle) top290,
      support_of_isTop (pair_frame_up angle) finishTop,
      support_of_isTop (pair_frame_350 angle) top350]

/-- A plan that escapes has length at least `2`. -/
theorem escape_bound {γ : ℝ → ℂ} (lipschitz : LipschitzWith 1 γ) (origin : γ 0 = 0)
    {length : ℝ} (escapes : Escapes γ length) : 2 ≤ length := by
  have continuous := lipschitz.continuous
  have nonneg : 0 ≤ length := by
    have home : (0 : ℂ) ∈ forest := ⟨le_rfl, by simp [height_pos.le]⟩
    obtain ⟨time, within, _⟩ := escapes 0 home 1 (by simp)
    exact within.1.trans within.2
  obtain ⟨angle, start, finish, time, startTop, finishTop, timeTop, early, late⟩ :=
    far_support_between continuous nonneg
  obtain ⟨time190, top190⟩ := exists_isTop continuous nonneg (angle + sideTurn)
  obtain ⟨time250, top250⟩ := exists_isTop continuous nonneg (angle + farTurn)
  obtain ⟨time290, top290⟩ := exists_isTop continuous nonneg (angle - farTurn)
  obtain ⟨time350, top350⟩ := exists_isTop continuous nonneg (angle + sideTurn + farTurn)
  rcases timeTop with farTop | farTop
  · have between : (![start, time190, time, time290, finish, time350] : Fin 6 → ℝ) 0 ≤
        (![start, time190, time, time290, finish, time350] : Fin 6 → ℝ) 2 ∧
        (![start, time190, time, time290, finish, time350] : Fin 6 → ℝ) 2 ≤
          (![start, time190, time, time290, finish, time350] : Fin 6 → ℝ) 4 := by
      simp only [Matrix.cons_val, Fin.isValue]
      exact ⟨early, late⟩
    obtain ⟨order, good, ordered⟩ := exists_good_order (Or.inl rfl) (Or.inl between)
    exact good_chord_bound lipschitz origin escapes
      (chordContacts_of_tops startTop top190 farTop top290 finishTop top350) good ordered
  · have between : (![start, time190, time250, time, finish, time350] : Fin 6 → ℝ) 0 ≤
        (![start, time190, time250, time, finish, time350] : Fin 6 → ℝ) 3 ∧
        (![start, time190, time250, time, finish, time350] : Fin 6 → ℝ) 3 ≤
          (![start, time190, time250, time, finish, time350] : Fin 6 → ℝ) 4 := by
      simp only [Matrix.cons_val, Fin.isValue]
      exact ⟨early, late⟩
    obtain ⟨order, good, ordered⟩ := exists_good_order (Or.inr rfl) (Or.inl between)
    exact good_chord_bound lipschitz origin escapes
      (chordContacts_of_tops startTop top190 top250 farTop finishTop top350) good ordered

/-- Gibbs' conjecture: the shortest plan that always escapes the 80-80-20
forest has length `2`. -/
theorem bellmanConstant_eq_two : bellmanConstant = 2 :=
  le_antisymm bellmanConstant_le_two
    (le_csInf ⟨2, by norm_num, escapeLength_two⟩ fun _ ⟨_, _, lipschitz, origin, escapes⟩ =>
      escape_bound lipschitz origin escapes)

end BellmanForest
