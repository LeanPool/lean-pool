/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Relabel
public import LeanPool.FiniteStateNormality.Agafonov.StateVisits
public import LeanPool.FiniteStateNormality.Agafonov.FiniteOutput

/-!
# Nonnegative Gambler
-/

@[expose] public section

namespace Agafonov
open scoped BigOperators
noncomputable section

open Classical in
/-- A fair finite-state weight model allowing zero multipliers. -/
structure NonnegativeGambler (α : Type u) (Q : Type v) [Fintype α] where
  /-- Next control state after reading a symbol. -/
  step : Q → α → Q
  /-- Initial control state before the first letter. -/
  start : Q
  /-- Nonnegative capital multiplier on a state and symbol. -/
  factor : Q → α → ℝ
  factor_nonneg : ∀ q a, 0 ≤ factor q a
  fair : ∀ q, ∑ a, factor q a = Fintype.card α

namespace NonnegativeGambler
variable {α : Type u} {Q : Type v} [Fintype α]

open Classical in
/-- Run the control transitions on a finite word from the given state. -/
def run (G : NonnegativeGambler α Q) (q : Q) (u : List α) : Q := List.foldl G.step q u

open Classical in
/-- Multiply the wagers along a finite word starting with unit capital. -/
def capital (G : NonnegativeGambler α Q) (q : Q) : List α → ℝ
  | [] => 1
  | a :: u => G.factor q a * G.capital (G.step q a) u

open Classical in
theorem capital_nonneg (G : NonnegativeGambler α Q) (q : Q) (u : List α) :
    0 ≤ G.capital q u := by
  induction u generalizing q with
  | nil => exact zero_le_one
  | cons a u ih => exact mul_nonneg (G.factor_nonneg q a) (ih _)

open Classical in
theorem capital_append (G : NonnegativeGambler α Q) (q : Q) (u v : List α) :
    G.capital q (u ++ v) = G.capital q u * G.capital (G.run q u) v := by
  induction u generalizing q with
  | nil => simp [capital, run]
  | cons a u ih => simp [capital, run, ih, mul_assoc]

open Classical in
/-- The all-state fairness field gives the induced capital's exact martingale identity. -/
theorem sum_capital_next (G : NonnegativeGambler α Q) (q : Q) (u : List α) :
    (∑ a, G.capital q (u ++ [a])) = (Fintype.card α : ℝ) * G.capital q u := by
  simp only [capital_append, capital, mul_one, ← Finset.mul_sum, G.fair]
  exact mul_comm _ _

open Classical in
theorem capital_prefix_succ (G : NonnegativeGambler α Q) (x : ℕ → α) (n : ℕ) :
    G.capital G.start (prefixList x (n + 1)) = G.capital G.start (prefixList x n) *
      G.factor (G.run G.start (prefixList x n)) (x n) := by
  rw [prefix_add, capital_append]
  simp [prefixList, capital]

open Classical in
/-- Whether the wager factor is strictly positive for every symbol at this state. -/
def PositiveState (G : NonnegativeGambler α Q) (q : Q) : Prop := ∀ a, 0 < G.factor q a

open Classical in
/-- Neutralize every state that has a zero multiplier; the transition graph is unchanged. -/
def positiveVersion (G : NonnegativeGambler α Q) : PositiveGambler α Q where
  step := G.step
  start := G.start
  factor q a := if G.PositiveState q then G.factor q a else 1
  factor_pos q a := by split <;> [exact ‹G.PositiveState q› a; exact zero_lt_one]
  fair q := by by_cases h : G.PositiveState q <;> simp [h, G.fair]

open Classical in
theorem positiveVersion_run (G : NonnegativeGambler α Q) (q : Q) (u : List α) :
    G.positiveVersion.run q u = G.run q u := rfl

open Classical in
/-- Positive capital on a finite input forces positive raw weights on its state-selected letters. -/
theorem selected_factor_pos_of_capital_pos (G : NonnegativeGambler α Q) (t p : Q)
    (u : List α) (hcap : 0 < G.capital p u) :
    ∀ a ∈ (G.positiveVersion.visitSelector t).select p u, 0 < G.factor t a := by
  induction u generalizing p with
  | nil => simp [Selector.select]
  | cons z u ih =>
    change 0 < G.factor p z * G.capital (G.step p z) u at hcap
    have hboth : 0 < G.factor p z ∧ 0 < G.capital (G.step p z) u := by
      rcases mul_pos_iff.mp hcap with hp | hn
      · exact hp
      · exact False.elim ((not_lt_of_ge (G.factor_nonneg p z)) hn.1)
    rw [PositiveGambler.visitSelector_select_cons]
    by_cases hp : p = t
    · rw [ite_eq_left hp]
      intro a ha
      rcases List.mem_cons.mp ha with ha | ha
      · subst a
        simpa only [hp] using hboth.1
      · exact ih (G.step p z) hboth.2 a ha
    · rw [ite_eq_right hp]
      exact ih (G.step p z) hboth.2

open Classical in
/-- On a normal input with capital never zero, every infinitely visited state has positive
  weights. -/
theorem positiveState_of_infinite_visit {b : ℕ} [Finite Q]
    (G : NonnegativeGambler (Fin b) Q) (hb : 2 ≤ b) (x : ℕ → Fin b)
    (hx : IsNormal x) (hcap : ∀ n, 0 < G.capital G.start (prefixList x n))
    (q : Q) (hI : (G.positiveVersion.visitSelector q).InfiniteOutput x) : G.PositiveState q := by
  let := Fintype.ofFinite Q
  let M := G.positiveVersion.visitSelector q
  obtain ⟨y, hy⟩ := hI.exists_produces
  have hyn := M.normal_output_of_finite hb hx hI hy
  intro a
  obtain ⟨k, hk⟩ := hyn.block_occurs [a]
  have hka : y k = a := by simpa [prefixList] using hk
  obtain ⟨n, hn⟩ := hI.exists_exact_length (k + 1)
  have hmem : a ∈ prefixList y (k + 1) := by
    rw [← hka]
    exact List.mem_ofFn.mpr ⟨⟨k, by omega⟩, rfl⟩
  have hsel : a ∈ M.select M.start (prefixList x n) := by
    rw [hy n, hn]
    exact hmem
  exact G.selected_factor_pos_of_capital_pos q G.start (prefixList x n) (hcap n) a hsel

open Classical in
/-- All sufficiently late visited states agree with the positive neutralization. -/
theorem eventually_positiveState {b : ℕ} [Finite Q]
    (G : NonnegativeGambler (Fin b) Q) (hb : 2 ≤ b) (x : ℕ → Fin b)
    (hx : IsNormal x) (hcap : ∀ n, 0 < G.capital G.start (prefixList x n)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → G.PositiveState (G.run G.start (prefixList x n)) := by
  let := Fintype.ofFinite Q
  let H := G.positiveVersion
  have hstate (q : Q) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      G.run G.start (prefixList x n) = q → G.PositiveState q := by
    by_cases hq : G.PositiveState q
    · exact ⟨0, fun _ _ _ => hq⟩
    · have hI : ¬ (H.visitSelector q).InfiniteOutput x :=
        fun hI => hq (G.positiveState_of_infinite_visit hb x hx hcap q hI)
      obtain ⟨N, hN⟩ := (H.visitSelector q).eventually_not_keep_of_not_infiniteOutput x hI
      refine ⟨N, fun n hn he => ?_⟩
      have hf := hN n hn
      have ht : (H.visitSelector q).keep ((H.visitSelector q).run (H.visitSelector q).start
          (prefixList x n)) = true := by
        change decide ((H.visitSelector q).run H.start (prefixList x n) = q) = true
        rw [H.visitSelector_run]
        change decide (G.run G.start (prefixList x n) = q) = true
        rw [he]
        simp
      cases hf.symm.trans ht
  choose N hN using hstate
  refine ⟨∑ q, N q, fun n hn => ?_⟩
  let q := G.run G.start (prefixList x n)
  exact hN q n (le_trans
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)) hn) rfl

open Classical in
theorem eventual_zero_of_zero_prefix (G : NonnegativeGambler α Q) (x : ℕ → α)
    (N : ℕ) (hN : G.capital G.start (prefixList x N) = 0) :
    ∀ n : ℕ, N ≤ n → G.capital G.start (prefixList x n) = 0 := by
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [prefix_add, capital_append, hN, zero_mul]

end NonnegativeGambler
end
end Agafonov
