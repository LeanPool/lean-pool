/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Search

/-! # Width twelve with the first three reflected moments -/
public section
namespace LiebAll.Rank.Twelve
open Finset

/-- Four consecutive values of the reflected strip product for computing finite differences. -/
structure Samples where
  /-- The product evaluated at 23. -/
  a : ℕ
  /-- The product evaluated at 24. -/
  b : ℕ
  /-- The product evaluated at 25. -/
  c : ℕ
  /-- The product evaluated at 26. -/
  d : ℕ

/-- The four values of the empty strip product. -/
@[expose] def Samples.unit : Samples := ⟨1,1,1,1⟩

/-- Updates the four product values after adjoining an entry. -/
@[expose] def Samples.push (v : Samples) (x : ℕ) : Samples :=
  ⟨v.a*(23-x),v.b*(24-x),v.c*(25-x),v.d*(26-x)⟩

/-- The first forward difference of the reflected product at 23. -/
@[expose] def Samples.one (v : Samples) := v.b-v.a
/-- The second forward difference of the reflected product at 23. -/
@[expose] def Samples.two (v : Samples) := v.c+v.a-2*v.b
/-- The third forward difference of the reflected product at 23. -/
@[expose] def Samples.three (v : Samples) := v.d+3*v.b-(3*v.c+v.a)

/-- The integer reward after multiplying by the three finite differences. -/
@[expose] def Samples.reward (v : Samples) :=
  435600*v.two*v.three + 217800*v.one*v.three + 6388800*v.one*v.two

/-- The price of a width-twelve coefficient jet relative to the consecutive base strip. -/
@[expose] def jetPrice (j : Jet) : ℤ :=
  let b := Jet.indices id 12
  let a₁ := (j.e₁ : ℤ) - b.e₁
  let a₂ := (j.e₂ : ℤ) - b.e₂ - b.e₁*a₁
  let a₃ := (j.e₃ : ℤ) - b.e₃ - b.e₂*a₁ - ((b.e₁ : ℤ)-1)*a₂
  3025*a₁ + 25*a₂ + 22*a₃

/-- Checks the initial full-strip price bound from the product values and coefficient jet. -/
@[expose] def basePass (A B U : ℕ) (v : Samples) (j : Jet) : Bool :=
  let C := up 10 12 * down 12 12
  let M := v.one*v.two*v.three
  decide ((B*16500 + C*(jetPrice j).toNat)*M ≤ A*16500*M + C*U*v.reward)

/-- The recursive full-strip search with a separate table of exceptional strips. -/
@[expose] def visit (exceptions : List (List ℕ)) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Samples → Jet → List ℕ → Bool
  | 0, _, A, B, U, v, j, T => decide (B ≤ A) || basePass A B U v j || exceptions.contains T
  | n+1, lo, A, B, U, v, j, T =>
      if B * top 22 0 (n+1) ≤ A * top 22 22 (n+1) then true else
        (List.range (23-n-lo)).all fun t =>
          let x := lo+t
          visit exceptions n (x+1) (A*(22+x)) (B*x) (U*(x+1)) (v.push x) (j.push (12+x)) (x::T)

/-- Runs the full width-twelve search from its initial products and empty strip. -/
@[expose] def scan (exceptions : List (List ℕ)) :=
  visit exceptions 12 2 (down 12 12) (up 10 12) 1 Samples.unit Jet.unit []

end LiebAll.Rank.Twelve
