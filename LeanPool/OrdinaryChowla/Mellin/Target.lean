/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Mellin.Basic
public import LeanPool.OrdinaryChowla.MarkedArithmetic.Bands
public import LeanPool.OrdinaryChowla.PrimeTwist.PrimeCount

/-! # The uniform periodic and Archimedean estimate -/

@[expose] public noncomputable section
open Finset
namespace Chowla.Mellin
open MarkedArithmetic PrimeTwist

/-- Logarithmic power used in the Mellin saving. -/
def saving (X : ℝ) := Real.log X ^ ((1 : ℝ) / 400)

/-- The interval family and each periodic weight may be selected after X.
The Archimedean parameter τ is common to every interval in the family. -/
def Target (ι : Type*) (X C : ℝ) : Prop :=
  ∀ {S : Finset ℕ} {P D Q H K τ : ℝ} {j : ℕ},
    BandBounds S P D H → BandBounds (dyadicPrimes Q) P Q H →
    D ≤ Q → Disjoint S (dyadicPrimes Q) →
    (Real.log X) ^ 44 ≤ Q → Q ≤ X ^ ((1 : ℝ) / 10) →
    (2 * (⌈D⌉₊:ℝ)) ^ j ≤ X ^ ((1 : ℝ) / 10) →
    3 * (H * (2 + 2 * ((j : ℝ) + 1))) ^ (j + 1) ≤ saving X →
    1 ≤ K → K < P → K ≤ saving X → |τ| ≤ X ^ C →
    ∀ {A : Finset ι} {B : ι → Finset ℕ}, Windows A B X → A.card * Q ^ 5 * K ≤ X →
    ∀ (q : ι → ℕ) (ψ : ι → ℕ → ℂ),
      (∀ i ∈ A, 0 < q i ∧ (q i : ℝ) ≤ K) →
      (∀ i ∈ A, Function.Periodic (ψ i) (q i)) →
      (∀ i ∈ A, ∀ n, ‖ψ i n‖ ≤ 1) →
      ∑ i ∈ A, ‖∑ n ∈ B i, tagged S (dyadicPrimes Q) j n * ψ i n *
        (n : ℂ) ^ ((τ : ℂ) * Complex.I)‖ ≤ X * (10 ^ 20 / saving X) * K ^ 2

end Chowla.Mellin
