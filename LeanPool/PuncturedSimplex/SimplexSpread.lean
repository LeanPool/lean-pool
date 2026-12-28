/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexCharge
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A lower bound on nonempty error sets from restrictions. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

variable {d : V → ℤ}

theorem spread (a : Form V)
    (pos : ∀ b, 0 ≤ coeff d ⊤ b)
    (ran : ∀ x, x ≠ 0 → d x = 0 ∨ d x = 1 ∨ d x = -1)
    (diag : d 0 = (holes d).card + (1 : ℤ))
    {T F : Finset V} (t : T ⊆ holes d) (f : F ⊆ flaws d a)
    (enough : (holes d).card < T.card + 2 * F.card) :
    Fintype.card V ≤ 2 * (flaws d a).card * 2 ^ (T.card + F.card) := by
  classical
  let U := Submodule.span (ZMod 2) (↑(T ∪ F) : Set V)
  have tr : T.card ≤ ((inner U).filter fun x => x ∈ holes d).card := by
    apply card_le_card
    exact fun x hx => mem_filter.mpr ⟨(in_inner U x).mpr
      (Submodule.subset_span (mem_union_left _ hx)), t hx⟩
  have fr : F.card ≤ ((inner U).filter fun x => x ∈ flaws d a).card := by
    apply card_le_card
    exact fun x hx => mem_filter.mpr ⟨(in_inner U x).mpr
      (Submodule.subset_span (mem_union_right _ hx)), f hx⟩
  have sm : Fintype.card U ≤ 2 ^ (T.card + F.card) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    exact Nat.pow_le_pow_right (by decide : (2 : ℕ) > 0)
      (le_trans (finrank_span_finset_le_card _) (card_union_le T F))
  have charge : ∑ u ∈ inner U, d u * spin (a u) ≤ (Fintype.card U : ℤ) - 1 := by
    rw [trace_debit a ran diag _ (by simp), inner_count]
    omega
  have h := (lower_trace pos a U).trans
    (mul_le_mul_of_nonneg_left charge (by positivity))
  have e := walsh_debit a ran diag
  have p : (Fintype.card V : ℤ) ≤ 2 * (flaws d a).card * (Fintype.card U : ℤ) := by
    have u := congrArg (fun t : ℤ => t * Fintype.card U) e
    linarith only [h, u]
  apply le_trans _ (Nat.mul_le_mul_left _ sm)
  exact_mod_cast p

end
end ThreeWeight.General.IntegralWalsh
