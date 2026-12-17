/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LogWeight.Center
public import LeanPool.OrdinaryChowla.LogWeight.Tuples

/-! # The low-frequency estimate for the cofactor polynomial

One threshold works for all characters and all admissible ordered prime
tuples. There is no upper restriction on the right endpoint.
-/

@[expose] public noncomputable section
open Finset Filter Complex
open scoped ArithmeticFunction.vonMangoldt
namespace Chowla.LogWeight

open ErdosGRH
open Chowla.Levels

theorem eventually_unmarked (hGRH : GRH.DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ X : ℝ in atTop,
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℝ) (a b : ℕ),
      (q : ℝ) ≤ (Real.log X) ^ (1 / 100 : ℝ) → |s| ≤ (Real.log X) ^ (1 / 100 : ℝ) →
      1 ≤ a → a ≤ b → X ^ (1 / 4 : ℝ) ≤ (b : ℝ) →
      ‖∑ n ∈ Icc a b, (L n : ℂ) * χ n * (n : ℂ) ^ ((s : ℂ) * I)‖ ≤
        (b : ℝ) / (Real.log X) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, _, hC⟩ := saving_grh hGRH
  filter_upwards [eventually_large C] with X hx q hq χ s a b hq' hs ha _ hb
  refine hx.interval (hC q χ) hq' hs ha ?_
  have hX := zero_lt_one.trans_le hx.base
  have hlog := Real.log_le_log (by positivity) hb
  rw [Real.log_rpow hX] at hlog
  linarith only [hlog]

theorem eventually_marked (hGRH : GRH.DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ X : ℝ in atTop,
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℝ)
      (S : Finset ℕ) (P j a b : ℕ),
      (q : ℝ) ≤ (Real.log X) ^ (1 / 100 : ℝ) → |s| ≤ (Real.log X) ^ (1 / 100 : ℝ) →
      (∀ p ∈ S, p.Prime ∧ p ≤ 2 * P) → (2 * (P : ℝ)) ^ j ≤ X ^ (1 / 10 : ℝ) →
      1 ≤ a → a ≤ b → X ^ (1 / 2 : ℝ) ≤ (b : ℝ) →
      ‖∑ n ∈ Icc a b, (L n : ℂ) * χ n * (Band.ν S j n : ℂ) * (n : ℂ) ^ ((s : ℂ) * I)‖ ≤
        (b : ℝ) / (Real.log X) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, _, hC⟩ := saving_grh hGRH
  filter_upwards [eventually_large C] with X hx q hq χ s S P j a b hq' hs hp hj ha _ hb
  exact hx.marked (hC q χ) hq' hs (fun v => (product_bounds hp hj v).1)
    (fun v => (product_bounds hp hj v).2) ha hb

end Chowla.LogWeight
