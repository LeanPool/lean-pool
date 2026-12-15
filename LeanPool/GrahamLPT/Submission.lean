/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GrahamLPT.LPTBound
public import LeanPool.GrahamLPT.LPTForm
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_lpt_le_optMakespan :
    ∀ {m n : ℕ} [NeZero m] (p : Fin n → ℝ),
      (∀ (j : Fin n), 0 ≤ p j) →
        ∀ (σ : Fin n → Fin m),
          GrahamLPT.IsLPTSchedule p σ →
            GrahamLPT.makespan p σ ≤ (4 / 3 - 1 / (3 * (↑m : ℝ))) * GrahamLPT.optMakespan m p :=
  _root_.GrahamLPT.lpt_le_optMakespan

public theorem problem_lpt_eq_bound_iff_graham :
    ∀ {m n : ℕ} [NeZero m],
      2 ≤ m →
        0 < n →
          ∀ (p : Fin n → ℝ),
            (∀ (j : Fin n), 0 < p j) →
              ((∃ (σ : Fin n → Fin m),
                  GrahamLPT.IsLPTSchedule p σ ∧
                    3 * (↑m : ℝ) * GrahamLPT.makespan p σ =
                      (4 * (↑m : ℝ) - 1) * GrahamLPT.optMakespan m p) ↔
                ∃ (a : ℝ) (e : Fin n ≃ Fin (2 * m + 1)),
                  0 < a ∧
                    ∀ (j : Fin n),
                      p j = a * GrahamLPT.grahamJobs m ((e : Fin n → Fin (2 * m + 1)) j)) :=
  _root_.GrahamLPT.lpt_eq_bound_iff_graham
