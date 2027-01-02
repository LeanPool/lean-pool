/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.Marker
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NeutralTensor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NeutralLinear
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Narrow

/-! # Horizontal markers in the neutral category -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

/-- Literal marker pencil for use with the right action on restrictions. -/
abbrev Coh.nmarker (W : Coh) [W.Coords] (T : OAI.NumberTheory.BSD.RADCOM.Tower) [T.CoreBridge] (s :
    Finset ℕ) :
    Pen T W.N :=
  (W.marker T s).narrow W.Neutral

end OAI.NumberTheory.BSD.RADCOM
