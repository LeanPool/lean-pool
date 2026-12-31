/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Filter.Cofinite

/-! convenience for cofinite on primes -/

public section
namespace OAI.NumberTheory.RankCircuits.XL

open Filter

theorem large_iff {P : Nat.Primes → Prop} :
    (∀ᶠ q in cofinite, P q) ↔ ∃ B : ℕ, ∀ q : Nat.Primes, B < q.val → P q := by
  have h : Function.Injective (fun q : Nat.Primes => q.val) := Nat.Primes.coe_nat_injective
  rw [← h.comap_cofinite_eq, Nat.cofinite_eq_atTop]
  exact (atTop_basis_Ioi.comap _).eventually_iff.trans (by simp only [true_and]; rfl)

theorem large_val (B : ℕ) : ∀ᶠ q : Nat.Primes in cofinite, B < q.val :=
  large_iff.mpr ⟨B, fun _ h => h⟩

end OAI.NumberTheory.RankCircuits.XL
