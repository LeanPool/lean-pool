/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import LeanPool.OhbaNRW.Main

/-!
# Sanity checks on the smallest cases

* `K33_not_two_choosable`: `K_{3,3}` is not 2-choosable (`|V| = 6 > 2·2+1`, so Ohba's bound is
  sharp here: the hypothesis of `OhbaNRW.ohba` fails).
* `cocktailParty_choosable`: the complete `k`-partite graph `K_{2,…,2}` is `k`-choosable
  (Erdős–Rubin–Taylor), a corollary of `OhbaNRW.ohba`; in particular `K_{2,2,2}` is
  3-choosable.
-/

@[expose] public section

open Finset

namespace OhbaNRW

/-- The three lists `{1,2}`, `{1,3}`, `{2,3}`. -/
def k33List : Fin 3 → Finset ℕ := ![{1, 2}, {1, 3}, {2, 3}]

/-- `K_{3,3}` is not 2-choosable. -/
theorem K33_not_two_choosable :
    ¬ ChoosableWith (completeBipartiteGraph (Fin 3) (Fin 3)) ℕ 2 := by
  intro h
  obtain ⟨f, hf⟩ := h (Sum.elim k33List k33List) (by
    intro v
    rcases v with i | i <;> fin_cases i <;> decide)
  have adj : ∀ i j : Fin 3, f (Sum.inl i) ≠ f (Sum.inr j) := fun i j => f.valid (by simp)
  have a0 := hf (.inl 0)
  have a1 := hf (.inl 1)
  have a2 := hf (.inl 2)
  have b0 := hf (.inr 0)
  have b1 := hf (.inr 1)
  have b2 := hf (.inr 2)
  simp only [Sum.elim_inl, Sum.elim_inr, k33List, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mem_insert, mem_singleton]
    at a0 a1 a2 b0 b1 b2
  have := adj 0 0
  have := adj 0 1
  have := adj 0 2
  have := adj 1 0
  have := adj 1 1
  have := adj 1 2
  have := adj 2 0
  have := adj 2 1
  have := adj 2 2
  omega

/-- The complete `k`-partite graph with parts of size two (cocktail party graph). -/
def cocktailParty (k : ℕ) : SimpleGraph (Fin k × Fin 2) := (⊤ : SimpleGraph (Fin k)).comap Prod.fst

/-- **Erdős–Rubin–Taylor.** `K_{2,…,2}` with `k` parts is `k`-choosable. -/
theorem cocktailParty_choosable (k : ℕ) (C : Type*) : ChoosableWith (cocktailParty k) C k := by
  apply ohba _ _ C
  · exact ⟨SimpleGraph.Coloring.mk (fun x => x.1) (fun h => by simpa [cocktailParty] using h)⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    omega

/-- `K_{2,2,2}` is 3-choosable. -/
theorem K222_three_choosable : ChoosableWith (cocktailParty 3) ℕ 3 :=
  cocktailParty_choosable 3 ℕ

end OhbaNRW
