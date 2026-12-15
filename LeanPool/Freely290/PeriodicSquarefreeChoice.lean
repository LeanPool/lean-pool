/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.RationalPeriodicAdaptiveTail

/-! A row may choose from a finite family of representation arguments.
The arguments can have different shift costs and ternary norm predicates. -/


@[expose] public section
namespace Freely290

/-- The data and indices for periodic squarefree option. -/
structure PeriodicSquarefreeOption (A : Matrix (Fin 4) (Fin 4) ℤ) (P : ℕ) where
  /-- The cost used in this certificate. -/
  cost : ℕ → ℕ
  /-- The good used in this certificate. -/
  good : ℕ → ℤ → Bool
  /-- The good mod used in this certificate. -/
  good_mod : ∀ w x y, x % (P : ℤ) = y % (P : ℤ) → good w x = good w y
  /-- The represents used in this certificate. -/
  represents :
    ∀ n w : ℕ, cost w ≤ n → good w (n : ℤ) = true → Represents A.toQuadraticForm' n

/-- The periodic squarefree choice tail data used to prove representability. -/
def periodicSquarefreeChoiceTail {A : Matrix (Fin 4) (Fin 4) ℤ} {P K : ℕ} (hp : 0 < P)
    (options : Fin K → PeriodicSquarefreeOption A P) (row : Fin P → Fin K × ℕ)
    (checked :
      ∀ r : Fin P,
        Squarefree (Nat.gcd r.val P) →
          (options (row r).1).good (row r).2 (r.val : ℤ) = true) :
    PeriodicShiftTailRepresentation A
    where
  period := P
  period_pos := hp
  cost r := (options (row r).1).cost (row r).2
  represents n hs
    hc := by
    let r : Fin P := ⟨n % P, Nat.mod_lt _ hp⟩
    have hgcd : Squarefree (Nat.gcd r.val P) :=
      by
      change Squarefree (Nat.gcd (n % P) P)
      rw [← Nat.gcd_rec]
      exact hs.squarefree_of_dvd (Nat.gcd_dvd_right P n)
    apply (options (row r).1).represents n (row r).2 hc
    rw [(options (row r).1).good_mod (row r).2 (n : ℤ) (r.val : ℤ)
        (by
          change (n : ℤ) % (P : ℤ) = ((n % P : ℕ) : ℤ) % (P : ℤ)
          simp)]
    exact checked r hgcd

end Freely290
