/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.ACT.Cert
public import LeanPool.EllipticCurveModularity.RankCircuits.Cash

/-! # Knots on an interval -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open scoped Classical in
/-- Subdivision center, total width `w`. -/
def knot (w : ℝ) {n : ℕ} (i : Fin n) : ℝ :=
  (i.val + 1/2 : ℝ) * (w/n) - w/2

variable {w : ℝ} (hw : 0 < w) {n : ℕ}

include hw

open scoped Classical in
theorem abs_knot_add (i : Fin n) :
    |knot w i| + w/n/2 ≤ w/2 := by
  cash [i.isLt] unfold [knot]

omit hw

open scoped Classical in
theorem knot_separate {i j : Fin n} (h : i ≠ j) :
    w/n ≤ |knot w i - knot w j| := by
  have : i.val ≠ j.val := fun e => h (Fin.ext e)
  cash unfold [knot]

open scoped Classical in
theorem knot_unique {i j : Fin n} {x : ℝ} (hi : |x - knot w i| < w / n / 2)
    (hj : |x - knot w j| ≤ w / n / 2) : i = j := by
  by_contra h
  cash [knot_separate (w := w) h]

open scoped Classical in
include hw in
theorem knot_cover (hn : 0 < n) {x : ℝ} (hx : |x| ≤ w / 2) :
    ∃ i : Fin n, |x - knot w i| ≤ w/n/2 := by
  let i := min ⌊(x+w/2)/(w/n)⌋₊ (n-1)
  have : i < n := lt_of_le_of_lt (min_le_right ..) (by omega)
  refine ⟨⟨i,this⟩, ?_⟩
  unfold knot
  change |x - ((i + 1/2 : ℝ)*_ - w/2)| ≤ _
  cash unfold [i]

open scoped Classical in
/-- Tangent line to square function at `a`, evaluated at `x`. -/
def tangent (a x : ℝ) := 2*a*x - a^2

open scoped Classical in
theorem tangent_lt {x a b : ℝ} (h : 2 * |x - a| < |a - b|) :
    tangent b x < tangent a x := by
  have : |x-a| < |x-b| := by cash
  unfold tangent
  nlinarith only [sq_lt_sq.mpr this]

open scoped Classical in
theorem tangent_knot {i : Fin n} {x : ℝ} (h : |x - knot w i| < w / n / 2)
    (j : Fin n) : tangent (knot w j) x ≤ tangent (knot w i) x ∧
      (tangent (knot w j) x = tangent (knot w i) x → i = j) := by
  by_cases e : i = j
  · simp [e]
  · have ne := tangent_lt (lt_of_lt_of_le (by linarith : 2*|x-knot w i| < w/n)
      (knot_separate e))
    exact ⟨ne.le, fun h => (ne.ne h).elim⟩

end OAI.NumberTheory.EllipticRank.Apex
