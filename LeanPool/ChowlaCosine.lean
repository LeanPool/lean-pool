/-
Copyright (c) 2026 Shengtong Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shengtong Zhang
-/

/- Modified by Lean Pool contributors for integration. -/
module

public import LeanPool.ChowlaCosine.Main

/-!
# A counterexample to Chowla's cosine conjecture

Source: url:https://github.com/shengtongz/chowla-cosine-counterexample/blob/23b05e1a1668ee82b595de99a9e870db95adb927/manuscript/chowla_prime_square.pdf
Authors: Shengtong Zhang
Status: verified
Main declarations: `ChowlaOpus.main_theorem`, `Erdos510.erdos_510`
Tags: harmonic-analysis, additive-combinatorics, analytic-number-theory, discrepancy
MSC: 42A05, 11L03, 11K38
-/

@[expose] public section

/- The conjecture signature is adapted from Formal Conjectures at 7db2ea3.
Copyright (c) 2025 The Formal Conjectures Authors. Apache License 2.0. -/
namespace Erdos510

open Real Filter
open scoped Finset

/-- The negation of the eventual square-root lower bound on cosine-sum depth. -/
theorem erdos_510 :
    ¬ ∃ (c : ℝ) (_hc : 0 < c),
      ∀ᶠ N in atTop, ∀ (A : Finset ℕ), 0 ∉ A → #A = N →
      ∃ θ, ∑ n ∈ A, cos (n * θ) < -c * sqrt N := by
  rintro ⟨c, hc, h⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h
  obtain ⟨A, hcard, hA⟩ := ChowlaOpus.main_theorem c hc N₀
  obtain ⟨θ, hθ⟩ := hN₀ A.card hcard (A.map ⟨PNat.val, PNat.coe_injective⟩)
    (by simp) (by simp)
  have key : -c * Real.sqrt (A.card : ℝ) <
      ∑ a ∈ A, Real.cos (2 * Real.pi * ((a : ℕ) : ℝ) * (θ / (2 * π))) :=
    hA (θ / (2 * π))
  have hsum : ∑ a ∈ A, Real.cos (2 * Real.pi * ((a : ℕ) : ℝ) * (θ / (2 * π))) =
      ∑ n ∈ A.map ⟨PNat.val, PNat.coe_injective⟩, cos (n * θ) := by
    simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hπ : π ≠ 0 := Real.pi_ne_zero
    congr 1
    field_simp
  linarith

end Erdos510
