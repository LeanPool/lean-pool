/-
Copyright (c) 2026 Lorenzo Coacci. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lorenzo Coacci
-/
module

public import LeanPool.CakeCutting.CutAndChoose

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

/-- The legal executions of a protocol, recording the agent and endpoints of each query:
[a,b] for Eval(i,a,b), or [a,y] for Cut(i,a,α) answered with y. -/
inductive ExecT {n : ℕ} (v : Fin n → Valuation) :
    Protocol n → (Fin n → Set ℝ) → List (Fin n × ℝ × ℝ) → Prop
  | done (A : Fin n → Set ℝ) : ExecT v (.done A) A []
  | eval (i : Fin n) (a b : ℝ) (k : ℝ≥0∞ → Protocol n) (A : Fin n → Set ℝ)
      (tr : List (Fin n × ℝ × ℝ)) :
      ExecT v (k ((v i).μ (Icc a b))) A tr → ExecT v (.eval i a b k) A ((i, a, b) :: tr)
  | cut (i : Fin n) (a : ℝ) (α : ℝ≥0∞) (k : ℝ → Protocol n) (y : ℝ) (A : Fin n → Set ℝ)
      (tr : List (Fin n × ℝ × ℝ)) : y ∈ cake → a ≤ y → (v i).μ (Icc a y) = α →
      ExecT v (k y) A tr → ExecT v (.cut i a α k) A ((i, a, y) :: tr)

/-- `Exec v P A q`: running P against v can return the pieces A after exactly q queries.
Cut answers may be any valid point. -/
def Exec {n : ℕ} (v : Fin n → Valuation) (P : Protocol n) (A : Fin n → Set ℝ) (q : ℕ) : Prop :=
  ∃ tr, ExecT v P A tr ∧ tr.length = q

variable {n : ℕ}

lemma Exec.exists_trace {v : Fin n → Valuation} {P : Protocol n} {A : Fin n → Set ℝ} {q : ℕ}
    (h : Exec v P A q) : ∃ tr, ExecT v P A tr ∧ tr.length = q :=
  h

lemma ExecT.toExec {v : Fin n → Valuation} {P : Protocol n} {A : Fin n → Set ℝ}
    {tr : List (Fin n × ℝ × ℝ)} (h : ExecT v P A tr) : Exec v P A tr.length :=
  ⟨tr, h, rfl⟩

lemma Exec.done {v : Fin n → Valuation} (A : Fin n → Set ℝ) : Exec v (.done A) A 0 :=
  (ExecT.done A).toExec

lemma Exec.eval {v : Fin n → Valuation} (i : Fin n) (a b : ℝ) (k : ℝ≥0∞ → Protocol n)
    (A : Fin n → Set ℝ) (q : ℕ) (h : Exec v (k ((v i).μ (Icc a b))) A q) :
    Exec v (.eval i a b k) A (q + 1) := by
  obtain ⟨tr, ht, rfl⟩ := h.exists_trace
  exact (ExecT.eval i a b k A tr ht).toExec

lemma Exec.cut {v : Fin n → Valuation} (i : Fin n) (a : ℝ) (α : ℝ≥0∞) (k : ℝ → Protocol n)
    (y : ℝ) (A : Fin n → Set ℝ) (q : ℕ) (hy : y ∈ cake) (hay : a ≤ y)
    (hvalue : (v i).μ (Icc a y) = α) (h : Exec v (k y) A q) :
    Exec v (.cut i a α k) A (q + 1) := by
  obtain ⟨tr, ht, rfl⟩ := h.exists_trace
  exact (ExecT.cut i a α k y A tr hy hay hvalue ht).toExec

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

/-- **Cut-and-choose is a 2-query RW protocol.** Every execution uses exactly 2 queries and
yields an envy-free allocation of the cake. -/
theorem cutAndChooseRW_correct (v : Fin 2 → Valuation) (A : Fin 2 → Set ℝ) (q : ℕ)
    (h : Exec v cutAndChooseRW A q) :
    q = 2 ∧ ∃ alloc : Allocation 2, alloc.piece = A ∧ EnvyFree v alloc := by
  obtain ⟨tr, htr, hlength⟩ := h.exists_trace
  subst q
  clear h
  cases htr with
  | cut _ _ _ _ y _ _ hy _ hyv hrec =>
  cases hrec with
  | eval _ _ _ _ _ _ hdone =>
  cases hdone
  refine ⟨rfl, ?_⟩
  rw [Icc_zero_eq y hy] at hyv ⊢
  exact cut_and_choose_at v y hyv

/-- Cut-and-choose can always be run: truthful agents can always answer its queries. -/
theorem cutAndChooseRW_runs (v : Fin 2 → Valuation) : ∃ A q, Exec v cutAndChooseRW A q := by
  obtain ⟨y, hy, hyv⟩ := exists_halving_cut (v 0)
  refine ⟨_, _, Exec.cut 0 0 (1 / 2) _ y _ _ hy hy.1 (by rw [Icc_zero_eq y hy]; exact hyv)
    (Exec.eval 1 0 y _ _ _ (Exec.done _))⟩

end Cake
