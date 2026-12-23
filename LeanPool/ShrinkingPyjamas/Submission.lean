/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ShrinkingPyjamas.Counterexample
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open scoped BigOperators

public theorem problem_counterSeq_isPositiveDivergent :
    Li2611.IsPositiveDivergentSeq Li2611.counterSeq :=
  Li2611.counterSeq_isPositiveDivergent

public theorem problem_counterSeq_antitone : Antitone Li2611.counterSeq :=
  Li2611.counterSeq_antitone

public theorem problem_counterSeq_no_tuple_cover :
    ∀ (N : ℕ) (ψ : Fin N → ℂ), (∀ i, ‖ψ i‖ = 1) →
      (⋃ i : Fin N, Li2611.pyjamaStripe (ψ i) (Li2611.counterSeq i.val)) ≠ Set.univ :=
  Li2611.counterSeq_no_tuple_cover

public theorem problem_tendsto_planarAvg :
    ∀ {P : ℂ → ℝ} (R : Li2611.TrigRep P),
      Filter.Tendsto (fun T : ℝ ↦ Li2611.planarAvg T P) Filter.atTop (nhds R.mean) :=
  Li2611.TrigRep.tendsto_planarAvg

public theorem problem_sum_abs_uTildeCoeff_le :
    ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 48 → ∀ L : ℕ,
      ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), |Li2611.uTildeCoeff δ L k| ≤ 9 :=
  Li2611.sum_abs_uTildeCoeff_le
