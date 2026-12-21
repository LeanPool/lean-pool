/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

/-! # Predictable elementary -/

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

structure PredictableElementary
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (P : Measure Ω) where
  count : ℕ
  left : Fin count → Set.Iic T
  right : Fin count → Set.Iic T
  left_le_right : ∀ k, left k ≤ right k
  coeff : Fin count → Ω → ℝ
  measurable_coeff : ∀ k, Measurable[ℱ (left k).1] (coeff k)
  memLp_coeff : ∀ k, MemLp (coeff k) 2 P

end PathLaws

end
