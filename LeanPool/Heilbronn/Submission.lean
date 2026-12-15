/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Heilbronn.Nine.Uniqueness
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_optimal_value :
    IsGreatest (Heilbronn.minAreaValues 9) ((9 * Real.sqrt 65 - 55) / 320) :=
  Heilbronn.Nine.optimal_value

public theorem problem_heilbronn_number :
    Heilbronn.heilbronnNumber 9 = (9 * Real.sqrt 65 - 55) / 320 :=
  Heilbronn.Nine.heilbronn_number

public theorem problem_optimal_configurations :
    ∀ (P : Fin 9 → Heilbronn.Point), (∀ i, P i ∈ Heilbronn.unitSquare) →
      (Heilbronn.minTriangleArea P = (9 * Real.sqrt 65 - 55) / 320 ↔
        Heilbronn.Congruent P Heilbronn.Nine.optimalConfiguration) :=
  Heilbronn.Nine.optimal_configurations
