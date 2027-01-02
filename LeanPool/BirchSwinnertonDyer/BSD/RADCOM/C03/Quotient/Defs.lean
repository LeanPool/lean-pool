/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Quotient.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Loc.Defs

/-! # Definitions for quotients -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

/-- Degree of the quotient bundle (for rational cuts). -/
def qdeg (W : Coh) (A : W.C.Ob) (U : W.G.Cut) : ℝ := W.d A - W.deg A U

/-- Upward lattice modification at a place, by target in its reduction.
The increase in `qdeg` measures the dual gap from specialization to target. -/
def Place.qmod {W : Coh} (v : W.Place) (h : ℝ) (A : W.C.Ob) (U : W.C.Cut) : W.C.Ob :=
  v.shift h (v.modif h A U)

end OAI.NumberTheory.BSD.RADCOM.Coh
