/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexFifteenPrefix
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Unifying both cases in the coordinate space of an arbitrary binary projective code. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh.Fifteen
open Finset
noncomputable section

open Farthest
variable {I : Type*} [Fintype I] {r k : ℕ}

/-- In any projective binary linear code of rank r ≥ 15 with length
between 2^r-r and 2^r-1, the distance, farthest words and farthest
cosets are determined by the length and omitted coordinate functionals. -/
theorem all_lengths (C : Binary I)
    (nz : ∀ i, columns C i ≠ 0) (inj : Function.Injective (columns C))
    (rank : Module.finrank (ZMod 2) C = r) (hr : 15 ≤ r)
    (hk : 1 ≤ k) (few : k ≤ r) (length : Fintype.card I = 2 ^ r - k) :
    let N := 2 ^ r
    let q := N / 2 - k
    let _ := Fintype.ofFinite C
    let _ := allForms (V := C)
    let m := if k = r then formula (missing (columns C)) r N else 1
    covering C q ∧ (farCosets C q).card = m ∧ (farWords C q).card = N * m := by
  let _ := Fintype.ofFinite C
  let _ := allForms (V := C)
  dsimp only
  by_cases eq : k = r
  · rw [ite_eq_left eq, eq]
    subst k
    exact intrinsic_counts C nz inj rank hr length
  · rw [ite_eq_right eq, mul_one]
    have pg : projective (columns C) := ⟨⟨column_full C, nz⟩, inj⟩
    have dim := (column_dim C).trans rank
    have size : Fintype.card (Form C) = 2 ^ r := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, dim]
    have count := missing_count pg
    have growth : r < 2 ^ r := Nat.lt_two_pow_self
    have sum : (missing (columns C)).card + 1 = k := by omega
    obtain ⟨cover, single, words⟩ := earlier pg dim hr (by omega)
    rw [column_code, sum] at cover single words
    exact ⟨cover, by rw [single, card_singleton], words⟩

end
end ThreeWeight.General.IntegralWalsh.Fifteen
