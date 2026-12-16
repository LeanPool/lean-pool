/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Helpers for `cheapLongPaths`: marked edges carry clipped cost at least `bHi`

Source: Part V, Section 2. If every marked edge of a path costs at least `b` after clipping at a
level `M ≥ b`, then the
clipped cost of the path is at least `b` times its number of marked edges.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

/-- A marked edge (a weight above `b`) still costs at least `b` after clipping at any level `M ≥ b`.
-/
theorem le_toReal_min_of_lt {b a : ℝ≥0} {M : ℝ≥0∞} (hbM : (b : ℝ≥0∞) ≤ M) (hba : b < a) :
    (b : ℝ) ≤ (min (a : ℝ≥0∞) M).toReal := by
  have hne : min (a : ℝ≥0∞) M ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
  have hle : (b : ℝ≥0∞) ≤ min (a : ℝ≥0∞) M :=
    le_min (by exact_mod_cast hba.le) hbM
  simpa using ENNReal.toReal_mono hne hle

/-- The sum of nonnegative terms dominates `b` times the number of terms on which a predicate holds
and the
term is at least `b`. -/
theorem mul_length_filter_le_sum {α : Type*} (l : List α) (f : α → ℝ) (b : ℝ) (p : α → Bool)
    (hf : ∀ a ∈ l, 0 ≤ f a) (hp : ∀ a ∈ l, p a = true → b ≤ f a) :
    b * ((l.filter p).length : ℝ) ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
      (fun x hx => hp x (List.mem_cons_of_mem a hx))
    have ha0 : 0 ≤ f a := hf a List.mem_cons_self
    by_cases hpa : p a = true
    · have hba : b ≤ f a := hp a List.mem_cons_self hpa
      rw [List.filter_cons_of_pos hpa, List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      nlinarith
    · rw [List.filter_cons_of_neg hpa, List.map_cons, List.sum_cons]
      linarith

end AhlbergHoffman.Strict.Improvement
