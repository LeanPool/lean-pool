/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module
public import LeanPool.Freely290.PeriodicSquarefreeChoice
public import LeanPool.Freely290.BalancedFiniteBool

/-! # Compact squarefree rows -/

@[expose] public section
namespace Freely290

theorem prime_square_not_dvd_row {r P p : ℕ} (hp : p.Prime) (hd : p ^ 2 ∣ P)
    (hs : Squarefree (Nat.gcd r P)) : r % p ^ 2 ≠ 0 := by
  intro h
  have hdiv : p ^ 2 ∣ Nat.gcd r P := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) hd
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hp (by simpa only [pow_two] using hdiv)

end Freely290
