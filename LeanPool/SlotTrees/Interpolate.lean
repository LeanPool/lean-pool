/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Bins
public import Mathlib.Data.Fintype.Prod

/-!
# Hitting an integer optimum

For the existence statement in Theorem 1 it suffices to hit a prescribed
number of bins between the trivial packing into triples and a lower bound
on OPT. This avoids needing the converse direction of the matching theorem.
Restore one item size at a time. OPT cannot jump by more than one, and
the original fractional plan remains feasible throughout.
-/

@[expose] public section

namespace SlotTree.Bins
open Finset
noncomputable section

variable {I : Type} [Fintype I] {C b L : ℕ} {w v : I → ℕ}

open scoped Classical in
theorem triples_fit (n : Fintype.card I ≤ b * 3) (sm : 3 * L ≤ C) :
    Packs C (fun _ : I => L) b := by
  let e : I ↪ Fin b × Fin 3 :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using n))
  refine ⟨fun i => (e i).1, ?_⟩
  intro u
  let s := univ.filter (fun i => (e i).1 = u)
  have size : s.card ≤ 3 := by
    have h : s.card ≤ (univ : Finset (Fin 3)).card := by
      apply card_le_card_of_injOn (fun i => (e i).2) (fun _ _ => mem_univ _)
      intro i hi j hj he
      exact e.injective (Prod.ext (((mem_filter.mp hi).2).trans (mem_filter.mp hj).2.symm) he)
    simpa using h
  have hh : ∑ i ∈ s, L ≤ C := by
    rw [sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_right L size).trans sm
  unfold s at hh
  rw [sum_filter] at hh
  convert hh using 1
  apply sum_congr rfl
  intro i _
  split_ifs <;> rfl

open scoped Classical in
theorem restore (x : I) (same : ∀ i, i ≠ x → w i = v i)
    (hx : w x ≤ C) (pack : Packs C v b) : Packs C w (b + 1) := by
  obtain ⟨f, h⟩ := pack
  let g := fun i => if i = x then Fin.last b else (f i).castSucc
  refine ⟨g, ?_⟩
  intro u
  induction u using Fin.lastCases with
  | last =>
    have hh : (∑ i, if i = x then w i else 0) ≤ C := by simpa using hx
    apply le_trans _ hh
    apply sum_le_sum
    intro i _
    by_cases hi : i = x
    · simp [g, hi]
    · simp [g, hi, Fin.castSucc_ne_last]
  | cast u =>
    apply le_trans _ (h u)
    apply sum_le_sum
    intro i _
    by_cases hi : i = x
    · simp [g, hi, Ne.symm (Fin.castSucc_ne_last u)]
    · simp [g, hi, same i hi]
      split_ifs <;> simp

open scoped Classical in
theorem interpolate (range : TwoThree C w) (low : C < 4 * L)
    (below : ∀ i, L ≤ w i) (sm : 3 * L ≤ C)
    (n : Fintype.card I ≤ (b + 1) * 3) (hard : ¬ Packs C w b) :
    ∃ v, TwoThree C v ∧ (∀ i, v i ≤ w i) ∧ Packs C v (b + 1) ∧ ¬ Packs C v b := by
  let u := fun (s : Finset I) (i : I) => if i ∈ s then w i else L
  have step (s : Finset I) (hs : ¬ Packs C (u s) b) :
      ∃ v, TwoThree C v ∧ (∀ i, v i ≤ w i) ∧ Packs C v (b + 1) ∧ ¬ Packs C v b := by
    have done (a : Finset I) (ha : ¬ Packs C (u a) b) (yes : Packs C (u a) (b + 1)) :
        ∃ v, TwoThree C v ∧ (∀ i, v i ≤ w i) ∧ Packs C v (b + 1) ∧ ¬ Packs C v b := by
      refine ⟨u a, ?_, ?_, yes, ha⟩
      · intro i
        have := range i
        dsimp [u]; split <;> omega
      · intro i
        dsimp [u]; split <;> simp [below]
    induction s using Finset.induction_on with
    | empty => exact done _ hs (by simpa [u] using (triples_fit n sm))
    | @insert x s _ ih =>
      by_cases hp : Packs C (u s) b
      · apply done _ hs
        apply restore x _ _ hp
        · intro i hi
          simp [u, hi]
        · have := range x
          simp [u]; omega
      · exact ih hp
  exact step univ (by simpa [u] using hard)

end
end SlotTree.Bins
