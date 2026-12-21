/-
Copyright (c) 2026 Vova Osmuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vova Osmuk
-/
module

public import LeanPool.SixthSombor.Main

/-!
Direct restatement of the fixed-order question in terms of the published
summand, with no reference to the proof's balance or cut definitions.
-/

@[expose] public section

open Finset SimpleGraph
noncomputable section
namespace SixthSombor.StatementCheck

/-- The sixth Sombor index written directly as the sum of the published edge weights. -/
def index {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift (α := V) (β := ℝ)
    ⟨fun u v => Real.pi * ((((G.degree u : ℝ) ^ 2 - (G.degree v : ℝ) ^ 2) /
      (Real.sqrt 2 + 2 * Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2))) ^ 2), by
        intro u v
        dsimp only
        rw [add_comm ((G.degree u : ℝ) ^ 2), div_pow, div_pow,
          ← neg_sub ((G.degree v : ℝ) ^ 2) ((G.degree u : ℝ) ^ 2), neg_sq]⟩ e

/-- The explicit sixth Sombor value of the complete split graph with `j` hubs. -/
def answer (n j : ℕ) : ℝ :=
  Real.pi * j * ((n : ℝ) - j) *
    ((((n : ℝ) - 1) ^ 2 - (j : ℝ) ^ 2) /
      (Real.sqrt 2 + 2 * Real.sqrt (((n : ℝ) - 1) ^ 2 + (j : ℝ) ^ 2))) ^ 2

theorem connected_problem (V : Type) [Fintype V]
    (n : ℕ) (hn : 3 ≤ n) (hv : Fintype.card V = n) :
    ∃! k : ℕ, (1 ≤ k ∧ k < n ∧ ∀ j : ℕ, 1 ≤ j → j < n → answer n j ≤ answer n k) ∧
      (∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj), G.Connected ∧ index G = answer n k) ∧
      (∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
        index G ≤ answer n k ∧
        (index G = answer n k ↔ ∃ H : Finset V, H.card = k ∧
          ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ (u ∈ H ∨ v ∈ H))) := by
  classical
  subst n
  have he (j : ℕ) : answer (Fintype.card V) j = SixthSombor.value (Fintype.card V) j :=
    (SixthSombor.value_formula _ _).symm
  simp only [he, ← SixthSombor.best_iff]
  obtain ⟨k, hk, hu⟩ := SixthSombor.unique_best hn
  obtain ⟨H, _, hc, h⟩ := SixthSombor.attained V hk
  exact ⟨k, ⟨hk, ⟨SixthSombor.splitGraph H, inferInstance, hc, h⟩,
    fun G _ _ => SixthSombor.maximum G hn hk⟩, fun j hj => hu j hj.1⟩

end SixthSombor.StatementCheck
