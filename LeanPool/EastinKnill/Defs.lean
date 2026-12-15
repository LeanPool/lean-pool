/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Basic

-- Modified by Lean Pool contributors for this port.

/-!
# Definitions for the Eastin–Knill theorem

The same definitions as in `Challenge.lean`.
-/

@[expose] public section

open Matrix

namespace EastinKnill

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- The tensor product `A₁ ⊗ ⋯ ⊗ Aₙ` of one operator `A i` on each site `i`, as a matrix on the
whole system, whose basis states are the functions `x` assigning to each site `i` a basis state
`x i` of that site. -/
def piKron (A : (i : ι) → Matrix (X i) (X i) ℂ) : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

/-- The operator `E` acting on site `i` alone: `E` on site `i` and the identity elsewhere. -/
def onSite (i : ι) (E : Matrix (X i) (X i) ℂ) : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ :=
  piKron (Function.update (fun j => (1 : Matrix (X j) (X j) ℂ)) i E)

/-- The **transversal** unitary `U₁ ⊗ ⋯ ⊗ Uₙ` given by one unitary `g i` on each site. -/
def transversal (g : (i : ι) → Matrix.unitaryGroup (X i) ℂ) :
    Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ :=
  piKron fun i => (g i : Matrix (X i) (X i) ℂ)

/-- A **code**: an orthogonal projector `P` (Hermitian and idempotent) onto the code space. -/
abbrev IsCodeProjector {n : Type*} [Fintype n] (P : Matrix n n ℂ) : Prop :=
  IsStarProjection P

/-- The code **detects every error on a single site**: for each site `i` and every operator `E`
on that site, `P E P` is a multiple of `P`. -/
def DetectsSingleSiteErrors (P : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ) : Prop :=
  ∀ (i : ι) (E : Matrix (X i) (X i) ℂ), ∃ c : ℂ, P * onSite i E * P = c • P

/-- The transversal unitary given by `g` is a **logical** gate: it preserves the code space,
`U P = P U`. -/
def IsLogical (P : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ)
    (g : (i : ι) → Matrix.unitaryGroup (X i) ℂ) : Prop :=
  transversal g * P = P * transversal g

section Blocks

variable {β : Type*} [Fintype β] {Y : β → ι → Type*} [∀ b i, Fintype (Y b i)]

/-- Several code blocks `b`, each with its own code `P b` on the sites `i` of block `b`, seen
together on the system grouped into **parts**: part `i` holds site `i` of every block, and a basis
state `x` of the whole system has coordinate `x i b` for site `i` of block `b`. The code of the
whole system is the tensor product of the block codes. -/
def blockCode (P : (b : β) → Matrix ((i : ι) → Y b i) ((i : ι) → Y b i) ℂ) :
    Matrix ((i : ι) → (b : β) → Y b i) ((i : ι) → (b : β) → Y b i) ℂ :=
  Matrix.of fun x y => ∏ b, P b (fun i => x i b) (fun i => y i b)

end Blocks

end EastinKnill
