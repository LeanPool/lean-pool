/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Strong

public section
namespace OAI.NumberTheory.BSD.RADCOM

class RestrictionTheory : Prop extends RFTransport, Coh.RTheory where
  regular_here (W : Coh) [W.Here] [W.TorComplete] [W.Scaled] (P : GoodSet) :
    W.RRegular P

attribute [instance] RestrictionTheory.regular_here

end OAI.NumberTheory.BSD.RADCOM
