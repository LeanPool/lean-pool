/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Law.Band

/-! # Input to the combination of prime rows -/

@[expose] public section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine

open Law

/-- Mean prime mark with one prime omitted, retaining the full denominator. -/
def otherMark (P p z : ℕ) : ℝ :=
  𝔼 q ∈ primes P, if q = p then 0 else Erase.mark q z

/-- The error after fitting a row at each prime, including the cost of its
intersections with the other prime rows. -/
def before {σ : Type*} (u : Cut) (T P H : ℕ) (W : ℕ → ℝ)
    (Z : ℕ → ℕ → σ) (A : σ → ℕ → Fin (P * H) → ℝ) (Y : Obs) : ℝ :=
  1 / (T * P : ℝ) * I u (T * P * 32) (fun X n =>
    𝔼 p ∈ primes P, 𝔼 v : Fin (P * H),
      Erase.mark p (n + v.val) * W (n + v.val) * (1 + otherMark P p (n + v.val)) *
        (A (Z X n) p v - Y X (n + v.val)) ^ 2)

end Chowla.Combine
