/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.FutureCocycleIndex
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ProcessSample
public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Quadrant

/-!
# Future variables

The source future variables: weights at I and both cocycles at all valid pairs rooted in I.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.Busemann

/-- The source future variables: weights at I and both cocycles at all valid pairs rooted in I. -/
def futureVariables (g : Quadrant → ℝ) (I : Set Lattice)
    (Bminus Bplus : SupportTilt g → Lattice → Lattice → ProcessSample → ℝ)
    (s : ProcessSample) :
    Sum {x : Lattice // x ∈ I} (FutureCocycleIndex g I) → ℝ :=
  fun j => match j with
  | .inl x => s.1 x.val
  | .inr q =>
      if q.right then Bplus q.tilt q.root q.target s
      else Bminus q.tilt q.root q.target s

end LPP.Busemann
