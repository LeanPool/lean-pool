/-
Copyright (c) 2026 Lorenzo Coacci. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lorenzo Coacci
-/
module

public import LeanPool.CakeCutting.SharpBound
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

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
# Three or more agents: every agent must be queried at least twice

In the standard Robertson–Webb model an Eval query reveals the value of one interval [a,b],
and a Cut query reveals one point y with v([a,y]) = α. Suppose agent i is asked only one
query, about the interval I. Then the protocol knows only v_i(I ∩ cake) and
v_i(cake \ I). The adversary may concentrate either of these two masses anywhere inside its
region.

Against uniform answers all pieces have length 1/n ≤ 1/3 (`equal_lengths`). One of the two
regions, call it J, has length at least 1/2. So a positive-length part of J lies in some other
agent j's piece. Moving all of J's value onto that part keeps agent i's single answer unchanged
and gives j's piece value at least 1/2, while i's piece keeps value at most 1/3. So i envies j.

So for n ≥ 3 every agent needs at least 2 queries. For n = 3 this raises the lower bound from
3·⌊3/2⌋ = 3 to 6 queries.

The argument uses interval Eval queries as in Robertson–Webb (and Procaccia 2009). It only uses
that each query concerns a single interval, so it also applies to prefix queries v([0,x]).
For three agents, the equal lengths of Aziz et al. (2026, Lemma 4.2) and the query-point constraint
(Lemma 4.3) already force six prefix queries, one per agent at each of two boundaries. With two
possible endpoints per query, the count of Proposition 4.4 gives three interval queries. This file
proves six in the interval model.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Cake

variable {n : ℕ}

/-- If agent i is asked exactly one query, the transcript entries addressed to her all carry
the same interval. -/
lemma single_entry {i : Fin n} : ∀ {tr : List (Fin n × ℝ × ℝ)}, cnt i tr = 1 →
    ∃ a b : ℝ, ∀ e ∈ tr, e.1 = i → e.2 = (a, b)
  | [], h => by simp [cnt] at h
  | e :: tr, h => by
    simp only [cnt] at h
    by_cases hei : e.1 = i
    · rw [ite_eq_left hei] at h
      have h0 : cnt i tr = 0 := by omega
      refine ⟨e.2.1, e.2.2, fun f hf hfi => ?_⟩
      rcases List.mem_cons.1 hf with rfl | hf
      · rfl
      · exfalso
        have : ∀ {tr : List (Fin n × ℝ × ℝ)}, cnt i tr = 0 → ∀ f ∈ tr, f.1 ≠ i := by
          intro tr
          induction tr with
          | nil => simp
          | cons g tr ih =>
            intro h0 f hf
            simp only [cnt] at h0
            rcases List.mem_cons.1 hf with rfl | hf
            · intro hg; rw [ite_eq_left hg] at h0; omega
            · exact ih (by split_ifs at h0 <;> omega) f hf
        exact this h0 f hf hfi
    · rw [ite_eq_right hei, zero_add] at h
      obtain ⟨a, b, hab⟩ := single_entry h
      exact ⟨a, b, fun f hf hfi => by
        rcases List.mem_cons.1 hf with rfl | hf
        · exact absurd hfi hei
        · exact hab f hf hfi⟩

/-- **Theorem (every agent is asked at least twice, n ≥ 3).** In every run of a correct
envy-free RW protocol against uniform agents, each agent receives at least 2 queries. -/
theorem each_agent_twice (hn : 3 ≤ n) (P : Protocol n) (hP : CorrectEF P) {A : Fin n → Set ℝ}
    {tr : List (Fin n × ℝ × ℝ)} (h : ExecT (fun _ => uniform) P A tr) (i : Fin n) :
    2 ≤ cnt i tr := by
  have h1 := each_agent_queried P hP h i
  by_contra hlt
  have hc : cnt i tr = 1 := by omega
  obtain ⟨a, b, hab⟩ := single_entry hc
  obtain ⟨alloc, halloc, -⟩ := hP _ A _ h.toExec
  have hA : IsPartition cake A := halloc ▸ alloc.isPartition
  have hu : ∀ l, uniform.μ (A l) = volume (A l) := fun l => by
    rw [uniform_apply, inter_eq_left.2 (hA.subset l)]
  -- all pieces have the same length x, and n·x = 1
  set x := volume (A i) with hxdef
  have hall : ∀ l, volume (A l) = x := fun l => equal_lengths P hP h l i
  have hnx : (n : ℝ≥0∞) * x = 1 := by
    have hsum := sum_piece_eq_one uniform alloc
    rw [halloc] at hsum
    simp only [hu, hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    exact hsum
  have hx0 : x ≠ 0 := by intro h0; rw [h0, mul_zero] at hnx; exact zero_ne_one hnx
  have hxT : x ≠ ⊤ := volume_ne_top_of_subset_cake (hA.subset i)
  have h2x : 2 * x < 1 := by
    calc 2 * x < 3 * x := (ENNReal.mul_lt_mul_iff_left hx0 hxT).2 (by norm_num)
      _ ≤ (n : ℝ≥0∞) * x := by gcongr; exact_mod_cast hn
      _ = 1 := hnx
  -- the two regions of the single query
  set Q := Icc a b ∩ cake with hQdef
  have hQm : MeasurableSet Q := measurableSet_Icc.inter measurableSet_cake
  have hQc : Q ⊆ cake := inter_subset_right
  have hQ'm : MeasurableSet (cake \ Q) := measurableSet_cake.diff hQm
  have hsplit := sdiff_add_of_subset_cake hQm hQc
  obtain ⟨J, hJm, hJc, hJ2, hJS⟩ : ∃ J : Set ℝ, MeasurableSet J ∧ J ⊆ cake ∧
      1 ≤ 2 * volume J ∧ (J ⊆ Icc a b ∨ Disjoint J (Icc a b)) := by
    by_cases hQ2 : 1 ≤ 2 * volume Q
    · exact ⟨Q, hQm, hQc, hQ2, Or.inl inter_subset_left⟩
    · refine ⟨cake \ Q, hQ'm, sdiff_subset, ?_, Or.inr ?_⟩
      · by_contra hQ'2
        push Not at hQ2 hQ'2
        have : 2 * volume (cake \ Q) + 2 * volume Q < 1 + 1 := ENNReal.add_lt_add hQ'2 hQ2
        rw [← mul_add, hsplit] at this
        norm_num at this
      · rw [Set.disjoint_left]
        intro y hy hyI
        exact hy.2 ⟨hyI, hy.1⟩
  have hbound := volume_region_le_piece hP h hA i hJm hJc (fun e he hei => by
    rw [hab e he hei]
    exact hJS)
  have hdouble : 2 * volume J ≤ 2 * x := by gcongr
  exact (not_le.2 h2x) (hJ2.trans hdouble)

/-- For n ≥ 3, every run of a correct envy-free RW protocol against uniform agents uses at least
2n queries. -/
theorem twice_lower_bound (hn : 3 ≤ n) (P : Protocol n) (hP : CorrectEF P)
    {A : Fin n → Set ℝ} {q : ℕ} (h : Exec (fun _ => uniform) P A q) : 2 * n ≤ q := by
  obtain ⟨tr, htr, rfl⟩ := h.exists_trace
  calc 2 * n = ∑ _i : Fin n, 2 := by simp [mul_comm]
    _ ≤ ∑ i, cnt i tr := Finset.sum_le_sum fun i _ => each_agent_twice hn P hP htr i
    _ = tr.length := sum_cnt tr

/-- **Theorem (three agents need at least 6 queries).** Every correct envy-free
Robertson–Webb protocol for 3 agents uses at least 6 queries when all three agents have
uniform valuations. -/
theorem three_agents_six (P : Protocol 3) (hP : CorrectEF P) {A : Fin 3 → Set ℝ} {q : ℕ}
    (h : Exec (fun _ => uniform) P A q) : 6 ≤ q :=
  twice_lower_bound le_rfl P hP h

/-- Existence form: a correct 3-agent protocol that always terminates has a run with at least
6 queries. -/
theorem three_agents_six_exists (P : Protocol 3) (hP : CorrectEF P)
    (hT : ∀ v, ∃ A q, Exec v P A q) :
    ∃ (v : Fin 3 → Valuation) (A : Fin 3 → Set ℝ) (q : ℕ), Exec v P A q ∧ 6 ≤ q := by
  obtain ⟨A, q, h⟩ := hT fun _ => uniform
  exact ⟨_, A, q, h, three_agents_six P hP h⟩

/-- Combined bound for all n: q ≥ n · max(⌊n/2⌋, 2) when n ≥ 3. -/
theorem combined_lower_bound (hn : 3 ≤ n) (P : Protocol n) (hP : CorrectEF P)
    {A : Fin n → Set ℝ} {q : ℕ} (h : Exec (fun _ => uniform) P A q) :
    n * max (n / 2) 2 ≤ q := by
  rcases le_total (n / 2) 2 with h2 | h2
  · rw [max_eq_right h2, mul_comm]; exact twice_lower_bound hn P hP h
  · rw [max_eq_left h2]; exact sharp_lower_bound P hP h

end Cake
