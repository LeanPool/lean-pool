/-
Copyright (c) 2026 Lorenzo Coacci. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lorenzo Coacci
-/
module

public import LeanPool.CakeCutting.Tools
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lift
import Mathlib.Tactic.Linarith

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

/-- Every valuation has a knife position that halves the cake. -/
lemma exists_halving_cut (v : Valuation) :
    ∃ x ∈ cake, v.μ (cake ∩ Iic x) = 1 / 2 :=
  exists_cut v.μ (S := cake) subset_rfl (c := 1 / 2)
    (by rw [v.cake_eq_one]; exact ENNReal.half_le_self)

lemma half_split {L R : ℝ≥0∞} (h : L + R = 1) : (1 / 2 ≤ L → R ≤ L) ∧ (¬ 1 / 2 ≤ L → L ≤ R) := by
  have hh : (1 : ℝ≥0∞) / 2 + 1 / 2 = 1 := ENNReal.add_halves 1
  have hLT : L ≠ ⊤ := fun hL => by simp [hL] at h
  have hRT : R ≠ ⊤ := fun hR => by simp [hR] at h
  lift L to NNReal using hLT
  lift R to NNReal using hRT
  have h' : (L : ℝ) + R = 1 := by exact_mod_cast h
  constructor
  · intro hL
    have : (1 / 2 : ℝ) ≤ L := by
      have : ((1 / 2 : NNReal) : ℝ≥0∞) ≤ L := by simpa using hL
      exact_mod_cast this
    have : (R : ℝ) ≤ L := by linarith
    exact_mod_cast this
  · intro hL
    have : (L : ℝ) < 1 / 2 := by
      have : (L : ℝ≥0∞) < ((1 / 2 : NNReal) : ℝ≥0∞) := by simpa using not_le.1 hL
      exact_mod_cast this
    have : (L : ℝ) ≤ R := by linarith
    exact_mod_cast this

/-- At a halving cut, letting agent 1 choose a preferred piece gives an envy-free allocation. -/
lemma cut_and_choose_at (v : Fin 2 → Valuation) (x : ℝ)
    (hL : (v 0).μ (cake ∩ Iic x) = 1 / 2) :
    ∃ A : Allocation 2, A.piece =
      (if 1 / 2 ≤ (v 1).μ (cake ∩ Iic x) then ![cake \ Iic x, cake ∩ Iic x]
       else ![cake ∩ Iic x, cake \ Iic x]) ∧ EnvyFree v A := by
  have hsum (i : Fin 2) : (v i).μ (cake ∩ Iic x) + (v i).μ (cake \ Iic x) = 1 := by
    rw [measure_split, (v i).cake_eq_one]
  have hR : (v 0).μ (cake \ Iic x) = 1 / 2 := by
    have h := hsum 0
    rw [hL] at h
    exact (ENNReal.add_right_inj (a := 1 / 2) (by simp)).1 (h.trans (ENNReal.add_halves 1).symm)
  have hP := isPartition_split cake measurableSet_cake x
  have hchoice := half_split (hsum 1)
  split_ifs with h
  · refine ⟨⟨_, hP.swap⟩, rfl, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hL, hR, hchoice.1 h]
  · refine ⟨⟨_, hP⟩, rfl, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hL, hR, hchoice.2 h]

/-- **Cut and choose.** For any two valuations, there is a knife position x ∈ [0,1] that agent 0
considers a fair halving, and an envy-free allocation that gives the two sides of the cut
[0,x] and (x,1] to the two agents. -/
theorem cut_and_choose (v : Fin 2 → Valuation) :
    ∃ x ∈ cake, (v 0).μ (cake ∩ Iic x) = 1 / 2 ∧
      ∃ A : Allocation 2, EnvyFree v A ∧
        (A.piece = ![cake \ Iic x, cake ∩ Iic x] ∨ A.piece = ![cake ∩ Iic x, cake \ Iic x]) := by
  obtain ⟨x, hx, hL⟩ := exists_halving_cut (v 0)
  obtain ⟨A, hA, hEF⟩ := cut_and_choose_at v x hL
  exact ⟨x, hx, hL, A, hEF, by split_ifs at hA <;> simp [hA]⟩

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
