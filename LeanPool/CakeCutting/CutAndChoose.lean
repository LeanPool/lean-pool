/-
Copyright (c) 2026 Lorenzo Coacci. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lorenzo Coacci
-/
module

public import LeanPool.CakeCutting.Tools
import Mathlib.Tactic.FinCases

/-
Upstream: https://github.com/lollococce/lean-envy-free-cake-cutting
Commit: fa71822dfe0b6d3df6096e31ae36388138dd1975
Originally released under MIT.

MIT License

Copyright (c) 2026 Lorenzo Coacci

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/-!
# Theorem 1: cut-and-choose (two agents)

Agent 0 cuts the cake at a point x where she values the left part [0,x] at exactly 1/2
(this x exists by the intermediate value theorem). Agent 1 takes whichever part she prefers;
agent 0 gets the other one. Nobody envies anybody.

We also prove that envy-freeness implies proportionality for complete allocations.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Cake

/-- **Cut and choose.** For any two valuations, there is a knife position x ∈ [0,1] that agent 0
considers a fair halving, and an envy-free allocation that gives the two sides of the cut
[0,x] and (x,1] to the two agents. -/
theorem cut_and_choose (v : Fin 2 → Valuation) :
    ∃ x ∈ cake, (v 0).μ (cake ∩ Iic x) = 1 / 2 ∧
      ∃ A : Allocation 2, EnvyFree v A ∧
        (A.piece = ![cake \ Iic x, cake ∩ Iic x] ∨ A.piece = ![cake ∩ Iic x, cake \ Iic x]) := by
  obtain ⟨x, hx, hL⟩ := exists_cut (v 0).μ (S := cake) subset_rfl (c := 1 / 2)
    (by rw [(v 0).cake_eq_one]; exact ENNReal.half_le_self)
  have hR : (v 0).μ (cake \ Iic x) = 1 / 2 := by
    have h := measure_split (v 0).μ cake x
    rw [hL, (v 0).cake_eq_one] at h
    have h2 : (1 : ℝ≥0∞) / 2 + 1 / 2 = 1 := ENNReal.add_halves 1
    exact (ENNReal.add_right_inj (a := 1 / 2) (by simp)).1 (h.trans h2.symm)
  have hP := isPartition_split cake measurableSet_cake x
  refine ⟨x, hx, hL, ?_⟩
  by_cases h : (v 1).μ (cake \ Iic x) ≤ (v 1).μ (cake ∩ Iic x)
  · refine ⟨⟨![cake \ Iic x, cake ∩ Iic x], hP.swap⟩, ?_, Or.inl rfl⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hL, hR, h]
  · refine ⟨⟨![cake ∩ Iic x, cake \ Iic x], hP⟩, ?_, Or.inr rfl⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hL, hR, (not_le.1 h).le]

/-- Two agents: an envy-free allocation always exists. -/
theorem exists_envyFree_two (v : Fin 2 → Valuation) : ∃ A : Allocation 2, EnvyFree v A := by
  obtain ⟨-, -, -, A, hA, -⟩ := cut_and_choose v
  exact ⟨A, hA⟩

/-- For allocations of the whole cake, envy-free implies proportional. -/
theorem EnvyFree.proportional {n : ℕ} {v : Fin n → Valuation} {A : Allocation n}
    (h : EnvyFree v A) : Proportional v A := by
  intro i
  have h1 : (1 : ℝ≥0∞) ≤ n * (v i).μ (A.piece i) := by
    calc (1 : ℝ≥0∞) = ∑ j, (v i).μ (A.piece j) := (sum_piece_eq_one (v i) A).symm
      _ ≤ ∑ _j : Fin n, (v i).μ (A.piece i) := Finset.sum_le_sum fun j _ => h i j
      _ = n * (v i).μ (A.piece i) := by simp
  rw [ENNReal.inv_le_iff_le_mul (by simp) (by simp)]
  exact h1

end Cake
