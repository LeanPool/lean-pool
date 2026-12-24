/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paths.Design

/-! # Adaptive iteration through an arbitrary finite number of lifts -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] [DecidableEq α]
  {w C ε t d b B E e σ β : ℝ} {T G H : α → α → ℝ}
  {U W R : Finset α} {V : ℕ → Finset α}

/-- Stability data on the original restricted kernel. The width b is
fixed once for all stages. B is the total permitted external loss. -/
structure Stable (w C ε t d b B σ β : ℝ) (T : α → α → ℝ)
    (U W : Finset α) (V : ℕ → Finset α) : Prop where
  design : Design w T U W V t d σ (3 * β / 4)
  majorant : Majorant w C ε T
  budget : Budget w C ε d b B
  loss : 16 * (B + 2 * b) ≤ β

namespace Stable

variable (h : Stable w C ε t d b B σ β T U W V)

include h

theorem alive (st : State w d b E T G R) (he : E ≤ B) :
    Design w G (U \ R) (W \ R) (fun i => V i \ R) (t / 2) (d / 2) σ (β / 2) :=
  h.design.survive st
    (by linarith [h.budget.small h.majorant.Cpos, h.budget.bpos, h.design.small])
    (by linarith [h.loss])

theorem advance (st : State w d b E T G R) (hh : Bounds w H) (hle : ∀ x y, H x y ≤ G x y)
    (hc : edges w G univ univ - edges w H univ univ ≤ e) (he : E + e ≤ B) :
    ∃ S : Finset α, R ⊆ S ∧ State w d b (E + e) T (survivors H S) S ∧
      d * mass w S ≤ 8 * (E + e) ∧
      Design w (survivors H S) (U \ S) (W \ S) (fun i => V i \ S)
        (t / 2) (d / 2) σ (β / 2) := by
  obtain ⟨S, hS, hst⟩ := st.update h.design.bounds h.majorant hh hle hc (h.budget.tight he)
  exact ⟨S, hS, hst, hst.sharp, h.alive hst he⟩

/-- The predicate P can carry the frequencies or central comparisons through
the iteration. At a given stage they need only be preserved after arbitrary
further restrictions to subsets of vertices. -/
theorem iterate (P : ℕ → (α → α → ℝ) → Finset α → Prop)
    (h₀ : P 0 T ∅) (n : ℕ) (he : 0 ≤ e) (hn : n * e ≤ B)
    (lift : ∀ j < n, ∀ G R, P j G R →
      Design w G (U \ R) (W \ R) (fun i => V i \ R) (t / 2) (d / 2) σ (β / 2) →
      ∃ H, Bounds w H ∧ (∀ x y, H x y ≤ G x y) ∧
        edges w G univ univ - edges w H univ univ ≤ e ∧
        ∀ S, R ⊆ S → P (j + 1) (survivors H S) S) :
    ∃ G R, P n G R ∧ State w d b (n * e) T G R ∧ d * mass w R ≤ 8 * (n * e) ∧
      Design w G (U \ R) (W \ R) (fun i => V i \ R) (t / 2) (d / 2) σ (β / 2) := by
  have cap (j : ℕ) (hj : j ≤ n) : j * e ≤ B :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) he).trans hn
  have aux (j : ℕ) (hj : j ≤ n) : ∃ G R, P j G R ∧ State w d b (j * e) T G R := by
    induction j with
    | zero =>
      refine ⟨T, ∅, h₀, ?_⟩
      simpa using (State.initial h.design.bounds h.budget.dpos.le h.budget.bpos)
    | succ i ih =>
      have hi : i ≤ n := Nat.le_of_succ_le hj
      obtain ⟨G, R, hp, st⟩ := ih hi
      obtain ⟨H, hh, hle, hc, hl⟩ := lift i hj G R hp (h.alive st (cap i hi))
      have hc' := cap (i + 1) hj
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hc' ⊢
      obtain ⟨S, hrs, st', _, _⟩ := h.advance st hh hle hc hc'
      exact ⟨_, S, hl S hrs, st'⟩
  obtain ⟨G, R, hp, st⟩ := aux n le_rfl
  exact ⟨G, R, hp, st, st.sharp, h.alive st hn⟩

end Stable
end Chowla.Paths
