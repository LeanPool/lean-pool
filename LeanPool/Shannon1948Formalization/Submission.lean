/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Shannon1948Formalization.Entropy.Final
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_entropyNat_unique :
    ∀
      (H :
        {α : Type} → [_inst : Fintype α] → LeanPool.Shannon1948Formalization.ProbDist α → ℝ),
      (LeanPool.Shannon1948Formalization.ShannonEntropyAxioms fun {α : Type} [Fintype α] ↦
          H) →
        ∀ {α : Type} [_inst : Fintype α] (p : LeanPool.Shannon1948Formalization.ProbDist α),
          H p =
            (-LeanPool.Shannon1948Formalization.K fun {α : Type} [Fintype α] ↦ H) *
              ∑ a : α, (↑p : α → ℝ) a * Real.log ((↑p : α → ℝ) a) :=
  _root_.LeanPool.Shannon1948Formalization.entropyNat_unique
