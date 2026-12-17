/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Jet

/-! # Full-strip search with both Schmidt prices -/

public section
namespace LiebAll.Rank

/-- Twice the multiplier for the degree-one price. -/
@[expose] def twice (q m a : ℕ) :=
  if q = 10 ∧ (m = 1 ∨ m = 2) ∧ m + 2 ≤ a then 2*m+1 else 2*m

/-- The integer upper allowance for the quadratic and cubic corrections used in the full strip
search. -/
@[expose] def reward (q u v m a b : ℕ) :=
  u*q*twice q m a + 2*v*q.choose 3*m*a*b

/-- The recursive certificate checker for full strips with a cubic correction. -/
@[expose] def search (q r D u v : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Jet → Bool
  | 0, _, A, B, U, V, m, a, b, j =>
      let C := up r q * down q q
      decide (2*B*D*V + 2*C*(j.price q u v).toNat*V ≤
        2*A*D*V + C*reward q u v m a b*U)
  | n+1, lo, A, B, U, V, m, a, _, j =>
      let hi := 2*q-2
      if B * top hi 0 (n+1) ≤ A * top hi (r+q) (n+1) then true else
        (List.range (hi+1-n-lo)).all fun t =>
          let x := lo+t
          search q r D u v n (x+1) (A*(r+q+x)) (B*x) (U*(x+1)) (V*(hi+1-x))
            (hi+1-x) m a (j.push (q+x))

/-- Initializes the cubic search for all q entries of a full strip. -/
@[expose] def cubicFull (q r D u v : ℕ) : Bool :=
  search q r D u v q (q-r) (down q q) (up r q) 1 1 0 0 0 Jet.unit

end LiebAll.Rank
