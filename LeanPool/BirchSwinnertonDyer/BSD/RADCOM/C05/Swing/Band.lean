/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Swing.Euler
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.EI.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Geom.Width

/-!
# Output of the swing argument

The degree obtained on a lattice of cuts, satisfying the energy inequality and
lane bounds. This file is concerned only with the properties internal to the lattice
and its degree (with reference also to the given lane-level data). External properties,
such as approximation by terms along a path, are treated separately.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard

open OAI.NumberTheory.HeckeWeil.AR Energy
universe uI uL

variable {B : Blocks} {v : Dims B}

/-- A lattice, lane decomposition and degree. -/
structure Band (O : Orchard.{uI, uL} v) where
  /-- The complete rank lattice of cuts. -/
  L : Type uL
  [inst : RankLat L]
  /-- The lane decomposition of `L` indexed by the orchard's lanes. -/
  blocks : OAI.NumberTheory.ShaFiniteness.Blocks L O.Lane
  /-- The degree on `L` with values in forms on `v`. -/
  h : Deg L (Form v)

namespace Band

attribute [instance] inst

variable {O : Orchard v} (S : O.Band)

/-- The lane properties. -/
structure Lanes : Prop where
  total : total S.L = 1
  len_block (a) : len (S.blocks.block a) = O.w a
  block_reg (a) : S.h.Reg (S.blocks.block a)
  block_deg (a) : S.h.deg (S.blocks.block a) = O.w a • O.g a
  top_deg : S.h.deg ⊤ = ∑ a, O.w a • O.g a
  fd_nonpos {X : Form v} : 0 ≤ X → (∀ a, X.dot (O.g a) = 0) →
    ∀ {F}, S.h.FinReg F → X.dot (S.h.fd F) ≤ 0

/-- All properties required internally. -/
structure Good : Prop extends S.Lanes where
  energy : S.h.EIGood O.euler

end Band
end OAI.NumberTheory.BSD.RADCOM.Orchard
