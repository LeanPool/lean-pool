/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Levels.Marks
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! # Tests of the marked sequence on disjoint integer intervals -/

@[expose] public noncomputable section
open Finset
open scoped ComplexConjugate
namespace Chowla.Mellin

/-- The marked Liouville sequence. -/
def tagged (S T : Finset ℕ) (j n : ℕ) : ℂ :=
  ((L n * Levels.Band.ν S j n * Levels.Band.mark T n : ℝ) : ℂ)

/-- Any family of disjoint subintervals in the observation window. -/
structure Windows {ι : Type*} (A : Finset ι) (B : ι → Finset ℕ) (X : ℝ) : Prop where
  disjoint : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (B i) (B j)
  convex : ∀ i ∈ A, (B i : Set ℕ).OrdConnected
  bounds : ∀ i ∈ A, ∀ n ∈ B i, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 3 * X

/-- Estimate on all intervals and all characters at a given ambient scale. -/
def CharBound (ι : Type*) (S T : Finset ℕ) (j : ℕ) (X Q K τ E : ℝ) : Prop :=
  ∀ (A : Finset ι) (B : ι → Finset ℕ), Windows A B X → A.card * Q ^ 5 ≤ X →
    ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ K → ∀ χ : DirichletCharacter ℂ q,
      (∑ i ∈ A, ‖∑ n ∈ B i, tagged S T j n * χ n *
        (n : ℂ) ^ ((τ : ℂ) * Complex.I)‖) ≤ X * E

end Chowla.Mellin
