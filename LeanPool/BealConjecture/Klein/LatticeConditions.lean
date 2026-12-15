/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Klein.Frame
public import LeanPool.BealConjecture.Klein.Params

/-!
# (3,4,7), initial lattice: local goal

 From an integer solution we get
the tensor in a frame. Locally testing that lattice (at 2, 3 and 5) gives

* complete integrality of the formulas for q, h, t in lattice coordinates;
* the mask restrictions for short-vector screening, at all primitive vectors;
* an obstruction to simultaneous realization of sift exceptions by the first
  two vectors of a basis.

The Bezout relation giving volume 1 to this frame and the above local results
are packaged in `LocalGoal`. The global argument uses this and the theory and
sift results of the Klein proof, to find a valuable short vector realizing one
of the candidates.
-/

@[expose] public section

namespace OAI.NumberTheory.Beal.Klein.Initial

/-- The function for the Klein finite exclusion, given by `(A.g3 v).map (· / 3)`. -/
def g (A : Form ℤ) (v : Vec ℤ) : Vec ℤ :=
  (A.g3 v).map (· / 3)

/-- The parameter for the Klein finite exclusion, given by `(g A v).dot ((A.M v).adj.mulVec (g
  A v))`. -/
def t (A : Form ℤ) (v : Vec ℤ) : ℤ :=
  (g A v).dot ((A.M v).adj.mulVec (g A v))

/-- The integral condition, expressed by `∀ v, A.g3 v = (g A v).scale 3`. -/
def Integral (A : Form ℤ) : Prop :=
  ∀ v, A.g3 v = (g A v).scale 3

/-- The row of type `InvData ℤ` used in the Klein finite exclusion. -/
def row (A : Form ℤ) (v : Vec ℤ) (j : ℤ) : InvData ℤ :=
  ⟨A.q v, A.h v, t A v, j⟩

/-- The primitive condition, expressed by `∃ w, v.dot w = 1`. -/
def Primitive (v : Vec ℤ) : Prop :=
  ∃ w, v.dot w = 1

/-- The legal data for the Klein finite exclusion, with `integral`, `indep`, `hv` among its
  fields. -/
structure Legal (A : Form ℤ) : Prop where
  integral : Integral A
  ok (v : Vec ℤ) (hv : Primitive v) : allowed (A.q v) (A.h v) (t A v)
  incompatible {v w : Vec ℤ} {i j : ℤ}
      (indep : Primitive (v.cross w))
      (hv : row A v i ∈ exceptions)
      (hw : row A w j ∈ exceptions) :
    False

/-- The initial of type `InvData ℤ` used in the Klein finite exclusion. -/
def initial (s : Solution) : InvData ℤ :=
  ⟨0, s.z, s.v, s.u^2⟩

/-- The local goal condition, expressed by `∀ s : Solution, ∃ a b : ℤ, a * s.z^3 + b * s.u^2 =
  1 ∧ Legal ((initial s).mainForm a b)`. -/
def LocalGoal : Prop :=
  ∀ s : Solution, ∃ a b : ℤ, a * s.z^3 + b * s.u^2 = 1 ∧
    Legal ((initial s).mainForm a b)

end OAI.NumberTheory.Beal.Klein.Initial
