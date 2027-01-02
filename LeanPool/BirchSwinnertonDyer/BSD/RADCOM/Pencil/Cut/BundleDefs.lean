/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Cut.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.Defs

/-! # Bundle conditions on pencil cuts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} {W : Coh} (F : Pen T W.C)

/-- Bundle-valued on the domain. -/
abbrev Bun : Prop := F.All W.Bundle

/-- Generic fiber. -/
abbrev gen : Pen T W.G := F.push W.η

/-- A cut family on the generic fiber which is pointwise regular. -/
def RegCut (X : HMat ℕ → W.G.Cut) : Prop :=
  ∀ ⦃u⦄, u ∈ F.dom → W.Reg (F.obj u) (X u)

/-- Pointwise saturate a generic cut. -/
def sat (X : HMat ℕ → W.G.Cut) (u : HMat ℕ) : W.C.Cut :=
  W.sat (F.obj u) (X u)

/-- Pointwise saturated submodule. -/
abbrev pre (X : HMat ℕ → W.G.Cut) : Pen T W.C :=
  F.sub (F.sat X)

/-- Quotient by the saturation. -/
abbrev post (X : HMat ℕ → W.G.Cut) : Pen T W.C :=
  F.quot (F.sat X)

/-- Cell between saturated cuts. -/
abbrev satCell (X Y : HMat ℕ → W.G.Cut) : Pen T W.C :=
  F.cell (F.sat X) (F.sat Y)

end OAI.NumberTheory.BSD.RADCOM.Pen
