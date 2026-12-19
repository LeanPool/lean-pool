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
# A first step toward query complexity: the Robertson–Webb model

In the Robertson–Webb (RW) model a protocol may only ask agents two kinds of queries:

* **Eval(i, a, b)**: "agent i, how much is the interval [a,b] worth to you?"
* **Cut(i, a, α)**: "agent i, name a point y ≥ a such that [a,y] is worth exactly α to you."

A protocol is a decision tree whose next step may depend on earlier answers. Its cost is the
number of queries asked. Upper bounds (Aziz–Mackenzie) and lower bounds (Procaccia's Ω(n²))
on envy-free cake cutting are statements about such trees.

Here we define protocols and their executions, and we certify cut-and-choose as a
2-query RW protocol: every execution against truthful agents is envy-free. A Cut query may
have many valid answers, for example when an interval is worth 0. The execution relation lets
the agent return any valid answer, so the theorem covers all of them.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Cake

/-- A Robertson–Webb protocol for n agents, as a decision tree. -/
inductive Protocol (n : ℕ) : Type
  /-- Stop and hand out the pieces. -/
  | done : (Fin n → Set ℝ) → Protocol n
  /-- Ask agent i the value of [a,b], then continue depending on the answer. -/
  | eval : Fin n → ℝ → ℝ → (ℝ≥0∞ → Protocol n) → Protocol n
  /-- Ask agent i for a point y ∈ [a,1] with value α on [a,y], then continue depending on y. -/
  | cut : Fin n → ℝ → ℝ≥0∞ → (ℝ → Protocol n) → Protocol n

/-- `Exec v P A q`: when the agents answer truthfully according to v, running P can end with
pieces A after exactly q queries. Cut answers may be any valid point. -/
inductive Exec {n : ℕ} (v : Fin n → Valuation) : Protocol n → (Fin n → Set ℝ) → ℕ → Prop
  | done (A : Fin n → Set ℝ) : Exec v (.done A) A 0
  | eval (i : Fin n) (a b : ℝ) (k : ℝ≥0∞ → Protocol n) (A : Fin n → Set ℝ) (q : ℕ) :
      Exec v (k ((v i).μ (Icc a b))) A q → Exec v (.eval i a b k) A (q + 1)
  | cut (i : Fin n) (a : ℝ) (α : ℝ≥0∞) (k : ℝ → Protocol n) (y : ℝ) (A : Fin n → Set ℝ)
      (q : ℕ) : y ∈ cake → a ≤ y → (v i).μ (Icc a y) = α → Exec v (k y) A q →
      Exec v (.cut i a α k) A (q + 1)

/-- Cut-and-choose in the RW model: Cut(0, 0, 1/2) returns y; Eval(1, 0, y) returns e.
Agent 1 takes [0,y] if e ≥ 1/2, otherwise (y,1]. -/
noncomputable def cutAndChooseRW : Protocol 2 :=
  .cut 0 0 (1 / 2) fun y => .eval 1 0 y fun e =>
    .done (if 1 / 2 ≤ e then ![cake \ Iic y, cake ∩ Iic y] else ![cake ∩ Iic y, cake \ Iic y])

lemma Icc_zero_eq (y : ℝ) (hy : y ∈ cake) : Icc 0 y = cake ∩ Iic y := by
  ext z; simp only [cake, mem_Icc, mem_inter_iff, mem_Iic] at hy ⊢
  constructor
  · rintro ⟨h0, h1⟩; exact ⟨⟨h0, h1.trans hy.2⟩, h1⟩
  · rintro ⟨⟨h0, -⟩, h1⟩; exact ⟨h0, h1⟩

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

/-- **Cut-and-choose is a 2-query RW protocol.** Every execution uses exactly 2 queries and
yields an envy-free allocation of the cake. -/
theorem cutAndChooseRW_correct (v : Fin 2 → Valuation) (A : Fin 2 → Set ℝ) (q : ℕ)
    (h : Exec v cutAndChooseRW A q) :
    q = 2 ∧ ∃ alloc : Allocation 2, alloc.piece = A ∧ EnvyFree v alloc := by
  cases h with
  | cut _ _ _ _ y _ q hy _ hyv h =>
  cases h with
  | eval _ _ _ _ _ q h =>
  cases h
  refine ⟨rfl, ?_⟩
  rw [Icc_zero_eq y hy] at hyv ⊢
  have hP := isPartition_split cake measurableSet_cake y
  have hsum : ∀ i, (v i).μ (cake ∩ Iic y) + (v i).μ (cake \ Iic y) = 1 := fun i => by
    rw [measure_split, (v i).cake_eq_one]
  have hR0 : (v 0).μ (cake \ Iic y) = 1 / 2 := by
    have h2 := hsum 0
    rw [hyv] at h2
    exact (ENNReal.add_right_inj (a := 1 / 2) (by simp)).1 (h2.trans (ENNReal.add_halves 1).symm)
  have h1 := half_split (hsum 1)
  split_ifs with he
  · refine ⟨⟨_, hP.swap⟩, rfl, ?_⟩
    intro i j; fin_cases i <;> fin_cases j <;> simp [hyv, hR0, h1.1 he]
  · refine ⟨⟨_, hP⟩, rfl, ?_⟩
    intro i j; fin_cases i <;> fin_cases j <;> simp [hyv, hR0, h1.2 he]

/-- Cut-and-choose can always be run: truthful agents can always answer its queries. -/
theorem cutAndChooseRW_runs (v : Fin 2 → Valuation) : ∃ A q, Exec v cutAndChooseRW A q := by
  obtain ⟨y, hy, hyv⟩ := exists_cut (v 0).μ (S := cake) subset_rfl (c := 1 / 2)
    (by rw [(v 0).cake_eq_one]; exact ENNReal.half_le_self)
  refine ⟨_, _, Exec.cut 0 0 (1 / 2) _ y _ _ hy hy.1 (by rw [Icc_zero_eq y hy]; exact hyv)
    (Exec.eval 1 0 y _ _ _ (Exec.done _))⟩

end Cake
