/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Weights and compatibility in a finite hard-core gas -/

@[expose] public section

namespace U1.OpenFace

open Finset

noncomputable section

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- Compatible sets of distinct object species in a finite repulsive gas. -/
def pairAllowed (conflict : Γ → Γ → Prop) (S : Finset Γ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬conflict x y

/-- Unnormalized finite hard-core gas weight, zero for a forbidden configuration. -/
def gasWeight (Allowed : Finset Γ → Prop) (activity : Γ → ℝ) (U : Finset Γ) : ℝ := by
  classical exact if Allowed U then ∏ γ ∈ U, activity γ else 0

/-- Finite partition function of the compatible-component gas. -/
def gasPartition (Allowed : Finset Γ → Prop) (activity : Γ → ℝ) : ℝ :=
  ∑ U : Finset Γ, gasWeight Allowed activity U

/-- Normalized law of a finite collection of mutually compatible occupied components. -/
def gasMass (Allowed : Finset Γ → Prop) (activity : Γ → ℝ) (U : Finset Γ) : ℝ :=
  gasWeight Allowed activity U / gasPartition Allowed activity

end
end U1.OpenFace
