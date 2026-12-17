/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Exceptions
import Mathlib.Tactic.Linarith

/-! # The local lift comparison problem

The objects carrying exceptional sets specify global lifts and every
local fiber before the residue or local test is revealed. Restricting
to a particular family of admissible observables is part of the object.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.LocalLift
open Minimax (length Exceptions fraction)

universe u

/-- Allowed observables and admissible global and local lifts. -/
structure Problem where
  /-- Space in which the lifts take their values. -/
  X : Type u
  /-- Admissibility condition on time-dependent observables. -/
  allowed : (ℕ → X → ℂ) → Prop
  /-- Lifts on the entire sequence. -/
  globalLifts : Set (ℕ → X)
  /-- Lifts available on each residue class modulo a given prime. -/
  localLifts : ∀ p : ℕ, Fin p → Set (ℕ → X)

/-- Real part of the mean observable evaluated on a global lift. -/
def overall {X : Type*} (N : ℕ) (F : ℕ → X → ℂ) (g : ℕ → X) : ℝ :=
  𝔼 n ∈ range N, (F n (g n)).re

/-- Mean real observation on a residue class using a local lift. -/
def along {X : Type*} (N : ℕ) {p : ℕ} (b : Fin p) (F : ℕ → X → ℂ) (h : ℕ → X) : ℝ :=
  𝔼 i ∈ range (length N b), (F (b.val + p * i) (h i)).re

namespace Problem

/-- Comparison with every global upper bound, equivalently the supremum
bound when the global family is nonempty and bounded. -/
def Good (D : Problem) (N : ℕ) {p : ℕ} (b : Fin p) (ε : ℝ) : Prop :=
  ∀ F, D.allowed F → ∀ h ∈ D.localLifts p b, ∀ A : ℝ,
    (∀ g ∈ D.globalLifts, (𝔼 n ∈ range N, (F n (g n)).re) ≤ A) →
      (𝔼 i ∈ range (length N b), (F (b.val + p * i) (h i)).re) ≤ A + ε

/-- One exceptional set of pairs works simultaneously for all test
families and all local lifts. -/
def Holds (D : Problem) (Q : Finset ℕ) (N : ℕ) (ε δ : ℝ) : Prop :=
  ∃ E : Exceptions Q, fraction Q.card E ≤ δ ∧
    ∀ p : Q, ∀ b, b ∉ E p → D.Good N b ε

variable {Q : Finset ℕ} {N p : ℕ} {b : Fin p} {D : Problem} {ε ε' δ δ' : ℝ}

lemma Good.mono (h : D.Good N b ε) (he : ε ≤ ε') : D.Good N b ε' :=
  fun F hF g hg A hA => (h F hF g hg A hA).trans (add_le_add le_rfl he)

lemma Holds.mono (h : D.Holds Q N ε δ) (he : ε ≤ ε') (hd : δ ≤ δ') :
    D.Holds Q N ε' δ' := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE.trans hd, fun p b hb => (h p b hb).mono he⟩

end Problem
end Chowla.LocalLift
