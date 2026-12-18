/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.OAI.GroupTheory.Kervaire.SignedIncidence

/-! Common definitions for a family of coupled incidence maps. -/
@[expose] public section

noncomputable section

open OAI OAI.KervaireIncidenceCurrent
open scoped ContDiff Matrix.Norms.L2Operator

namespace IdentitySystem.Fixed

variable {ι : Type} [Fintype ι] {K R : ι → Type}
  [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]

/-- The tuple of input matrices indexed by the equations. -/
abbrev Inputs (K : ι → Type) := ∀ i, Mat (K i)
/-- The tuple of target matrices on the enlarged coordinate spaces. -/
abbrev Target (K R : ι → Type) := ∀ i, Mat (K i ⊕ R i)
/-- The product of the ambient algebras for the individual incidence frames. -/
abbrev Frames (K R : ι → Type) := ∀ i, Alg (K i) (R i)
/-- The product of the horizontal tangent spaces of all rows. -/
abbrev Tangents (K R : ι → Type) :=
  ∀ i, Horizontal (K i) (R i)

/-- Extract the input matrix from each incidence frame. -/
def xs (p : Frames K R) : Inputs K := fun i => (p i).1

/-- Evaluate the coupled incidence map by applying the frame factors in each row. -/
def inc (F : ℝ × Inputs K → Target K R) (q : ℝ × Frames K R) : Target K R :=
  fun i => F (q.1, xs q.2) i * (q.2 i).2.1 *
    diag 1 (star (q.2 i).2.2) * star (q.2 i).2.1

/-- The initial model combining every input matrix with the negative identity on its auxiliary
block. -/
def modelF (q : ℝ × Inputs K) : Target K R := fun i => diag (q.2 i) (-1)

/-- Regard horizontal tangent data as a skew-adjoint element of the frame algebra. -/
def dirs (h : Tangents K R) : skewAdjoint.submodule ℝ (Frames K R) :=
  ⟨fun i => (direction (h i)).val, funext fun i => (direction (h i)).property⟩

/-- Evaluate a unitary tuple of frames at one row. -/
def frameAt (p : unitary (Frames K R)) (i : ι) : unitary (Alg (K i) (R i)) :=
  ⟨p.val i, congrFun p.property.1 i, congrFun p.property.2 i⟩

end IdentitySystem.Fixed
