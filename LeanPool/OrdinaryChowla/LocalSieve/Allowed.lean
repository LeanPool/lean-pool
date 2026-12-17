/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Interval.Set.OrdConnected

/-! # Piecewise Lipschitz test families on an interval

An interval partition on the real parameter induces a labelling of
the integers by order-connected fibres. Empty fibres are permitted.
The distance function may be a pseudometric on lifted coordinates.
-/

@[expose] public section
namespace Chowla.LocalSieve

/-- An admissible test with at most Q intervals, period at most Q, and
joint Lipschitz bound Q on each interval and residue class. -/
def Allowed {X : Type*} (N Q : ℕ) (d : X → X → ℝ) (F : ℕ → X → ℂ) : Prop :=
  (∀ n < N, ∀ x, ‖F n x‖ ≤ 1) ∧
  ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∃ c : ℕ → Fin Q,
    (∀ i, (c ⁻¹' {i}).OrdConnected) ∧
    ∀ n < N, ∀ m < N, c n = c m → n % q = m % q → ∀ x y,
      ‖F n x - F m y‖ ≤ (Q : ℝ) * (|(n : ℝ) / N - (m : ℝ) / N| + d x y)

end Chowla.LocalSieve
