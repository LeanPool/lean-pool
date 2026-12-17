/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveAudit

/-! # Integer comparisons for proper removals -/
public section
namespace LiebAll.Rank.Twelve
open Finset


@[expose] def prodN (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 1
  | x::xs => f x * prodN f xs

@[expose] def valN (T : List ℕ) (i : ℕ) : ℕ := prodN (i+·) T

@[expose] def adjDen (T : List ℕ) : ℕ := (35-T.length) * prodN (23-·) T

@[expose] def adjNum (T : List ℕ) (b : ℕ) : ℕ :=
  if b = 0 then adjDen T else prodN (22-·) T

@[expose] def altern (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | 1 => f 1
  | j+2 => f (j+2) + altern f j

@[expose] def coeffN (T : List ℕ) (k : ℕ) : ℤ :=
  let i := T.length
  if k ≤ i then
    let f := fun j => (i-k).choose j * valN T (13-i+j)
    let n := i-k
    (i.descFactorial k : ℤ) * ((altern f n : ℤ) - (if n = 0 then 0 else (altern f (n-1) : ℤ)))
  else 0
@[expose] def paymentN (T : List ℕ) (P : Plan) : ℤ :=
  (P.map fun ⟨b,k,p⟩ => ((p * adjNum T b : ℕ) : ℤ) * coeffN T k).sum

@[expose] def properOK (T : List ℕ) (P : Plan) : Bool :=
  let i := T.length
  decide (paymentN T P * ((up 10 i * down 12 i : ℕ) : ℤ) ≤
    ((10^12 * adjDen T * i.factorial : ℕ) : ℤ) *
    (((valN T 22 * down 12 i : ℕ) : ℤ) - (-1)^i * ((valN T 0 * up 10 i : ℕ) : ℤ)))

@[expose] def verify (L : List ℕ) (P : Plan) : Bool :=
  let T := L.toFinset
  decide L.Nodup && (P.all fun ⟨b,k,_⟩ => decide (1 ≤ k ∧ k ≤ 5 ∧ (b = 0 ∨ b = 1 ∧ 22 ∉ T))) &&
    decide (payment T P - credit T P * value T 1 ≤ 10^12 * gap T) &&
    (choices L).all fun Y => Y.length == 12 || properOK Y P

end LiebAll.Rank.Twelve
