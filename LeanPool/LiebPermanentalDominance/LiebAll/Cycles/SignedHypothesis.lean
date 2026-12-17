/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.CardEmbedding

/-! # The signed embedding bound

For each derangement, the summation over injections takes place inside
the norm. This is the signed cycle sum at phase radius one.
-/

public section

namespace LiebAll.Cycles

open Equiv

/-- The signed bound at a given frame cost, squared Frobenius norm, cap
and sequence of matching factors. -/
@[expose] def SignedHypothesis {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (H x M : ℝ) (R : ℕ → ℝ) : Prop :=
  ∀ (l : ℕ), 2 ≤ l → l ≤ n → ∀ π : Perm (Fin l), (∀ i, π i ≠ i) →
    ‖∑ f : Fin l ↪ Fin n, ∏ i, A (f i) (f (π i))‖ ≤
      Real.exp H * R π.cycleType.card * x^π.cycleType.card * M^(l - 2*π.cycleType.card)

end LiebAll.Cycles
