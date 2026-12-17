/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Ordinary correlations of the Liouville function -/

@[expose] public section
open Filter
open scoped Topology
namespace Chowla

/-- The Liouville function with values in the reals. -/
noncomputable def L (n : ℕ) : ℝ := ArithmeticFunction.liouville n

/-- The ordinary mean over the integers from one to N. -/
noncomputable def mean (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range N, f (i + 1)) / (N : ℝ)

/-- All nonempty finite shifted products have vanishing ordinary mean. -/
def ShiftChowla : Prop :=
  ∀ s : Finset ℕ, s.Nonempty →
    Tendsto (fun N => mean N (fun n => ∏ h ∈ s, L (n + h))) atTop (𝓝 0)

end Chowla
