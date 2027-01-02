/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Strong

/-! # Restriction theory interface -/

public section
namespace OAI.NumberTheory.BSD.RADCOM

/-- A theory with `RFTransport` and `RTheory` in which restriction objects are regular for complete
scaled cohomology theories. -/
class RestrictionTheory : Prop extends RFTransport, Coh.RTheory where
  regular_here (W : Coh) [W.Here] [W.TorComplete] [W.Scaled] (P : GoodSet) :
    W.RRegular P

attribute [instance] RestrictionTheory.regular_here

end OAI.NumberTheory.BSD.RADCOM
