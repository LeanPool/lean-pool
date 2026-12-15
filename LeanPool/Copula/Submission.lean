/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Copula.Sklar.General
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_sklarCopula :
    ∀ {d : ℕ} (μ : MeasureTheory.ProbabilityMeasure (Fin d → ℝ)),
      ∃ C, ProbabilityTheory.Copula.IsSklarCopula μ C :=
  _root_.ProbabilityTheory.Copula.exists_sklarCopula
