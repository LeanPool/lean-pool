/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.ClearOne

/-!
# Simultaneous clearance of all positive central coefficients

All degrees and all edges share one assignment to the vertices.
The constant coefficient is kept exactly as supplied.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {ι : Type*} [DecidableEq ι] {V : Finset ι} {E : Edges ι} {P : Finset ℕ}
  {N M l : ℕ} {H U : ℝ} {z : ι → ℕ → ℝ} {τ : ι → ℕ → ℤ}

/-- Conditions on a prescribed right factor in physical coordinates. -/
def LiftedFactor (N M : ℕ) (H : ℝ) (z : ι → ℕ → ℝ) (τ : ι → ℕ → ℤ)
    (x y : ι) (p q : ℕ) (D : ℕ → ℤ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ N →
    (M : ℤ) ^ i ∣ D i + (q : ℤ) ^ i * τ x i - (p : ℤ) ^ i * τ y i ∧
    |(q : ℝ) ^ i * z x i - (p : ℝ) ^ i * z y i - D i| ≤ H

/-- A choice of corrected real coefficients, independent of the edge. -/
structure Cleared (N M l : ℕ) (U H : ℝ) (z : ι → ℕ → ℝ) (τ : ι → ℕ → ℤ)
    (E : Edges ι) (V : Finset ι) (β : ι → ℕ → ℝ) : Prop where
  constantCoeff : ∀ x, β x 0 = z x 0
  bound : ∀ x ∈ V, ∀ i, 0 < i → i ≤ N → |β x i| ≤ residueBound l U H
  preserved : ∀ x ∈ V, ∀ y ∈ V, ∀ ⦃p q⦄, (p, q) ∈ E x y →
    ∀ D : ℕ → ℤ, LiftedFactor N M H z τ x y p q D →
    ∀ i, 0 < i → i ≤ N →
      (q : ℝ) ^ i * β x i - (p : ℝ) ^ i * β y i =
        (q : ℝ) ^ i * z x i - (p : ℝ) ^ i * z y i - D i

theorem LoopBudget.clear (h : LoopBudget E P V N M l U H)
    (he : ∀ ⦃x y p q⦄, (p, q) ∈ E x y → ∃ D : ℕ → ℤ, LiftedFactor N M H z τ x y p q D) :
    ∃ β : ι → ℕ → ℝ, Cleared N M l U H z τ E V β := by
  have each : ∀ i : ℕ, ∃ b : ι → ℝ, (i = 0 → ∀ x, b x = z x 0) ∧
      (0 < i → i ≤ N → ∀ x ∈ V, |b x| ≤ residueBound l U H) ∧
      (0 < i → i ≤ N → ∀ x ∈ V, ∀ y ∈ V, ∀ ⦃p q⦄, (p, q) ∈ E x y →
        ∀ D : ℕ → ℤ, LiftedFactor N M H z τ x y p q D →
        (q : ℝ) ^ i * b x - (p : ℝ) ^ i * b y =
          (q : ℝ) ^ i * z x i - (p : ℝ) ^ i * z y i - D i) := by
    intro i
    by_cases hi : 0 < i ∧ i ≤ N
    · have hh : ∀ ⦃x y p q⦄, (p, q) ∈ E x y →
          ∃ c : ℤ, CorrectedFactor M i (fun x => τ x i) x y p q c ∧
            |congruenceError i (fun x => z x i) x y p q c| ≤ H := by
        intro x y p q hpq
        obtain ⟨D, hD⟩ := he hpq
        exact ⟨D i, hD i hi.1 hi.2⟩
      obtain ⟨b, hb, h'⟩ := h.clear_one hi.1 hi.2 hh
      refine ⟨b, fun h => (hi.1.ne' h).elim, fun _ _ => hb, ?_⟩
      intro _ _ x hx y hy p q hpq D hD
      exact h' x hx y hy hpq (D i) (hD i hi.1 hi.2).1 (hD i hi.1 hi.2).2
    · exact ⟨fun x => z x 0, fun _ _ => rfl, fun h₁ h₂ => (hi ⟨h₁, h₂⟩).elim,
        fun h₁ h₂ => (hi ⟨h₁, h₂⟩).elim⟩
  choose b hb using each
  refine ⟨fun x i => b i x, (hb 0).1 rfl, fun x hx i h₁ h₂ => (hb i).2.1 h₁ h₂ x hx, ?_⟩
  intro x hx y hy p q hpq D hD i hi hiN
  exact (hb i).2.2 hi hiN x hx y hy hpq D hD

end Chowla.PrimeTwist.Spectrum
