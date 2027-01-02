/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Cut.BundleDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Quotient.Defs

/-! Pointwise costs of generic cuts, used in width calculations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

variable {T : Tower} {W : Coh} (F : Pen T W.C)

/-- Degree of the bundle under the cut. -/
abbrev cutDeg (X : HMat ℕ → W.G.Cut) (u : HMat ℕ) : ℝ :=
  W.deg (F.obj u) (X u)

/-- Degree of the quotient by the cut (cost). -/
abbrev qdeg (X : HMat ℕ → W.G.Cut) (u : HMat ℕ) : ℝ :=
  W.qdeg (F.obj u) (X u)

end OAI.NumberTheory.BSD.RADCOM.Pen
