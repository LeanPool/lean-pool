/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.Manifold
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.Binary
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.AG.Bundle
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Shear identity interface. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A shear identity for the first-cohomology bundle associated to
a line of indefinite binary width `B`. Used to compute slope. -/
def Shear (B : BMat) (U : Bundle surf I) : Prop :=
  ∀ (z : BVec), ∃ L : Line (surf.prod M), ∀ n : ℤ,
    ∃ f ∈
      (U.pull (fst _ _ + (n * B.det) • (snd _ _ ≫ path 0 z))).hom
        ((U.pull (fst _ _)).twist
          (n • L - (n^2 * B.det * qval B.adjugate z) • theta.pull (snd _ _))),
      IsUnit f

end OAI.NumberTheory.BSD.RADCOM.C11EC
