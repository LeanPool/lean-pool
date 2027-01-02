/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Split.Retention
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.Here
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Defs

/-! # Signature of retention theory -/

namespace OAI.NumberTheory.BSD.RADCOM.Split

/-- The property that suitable categories `W` satisfy `ReturnsRetained`. -/
public class RetentionTheory : Prop where
  returnsRetained (W : Coh) [W.Here] [W.Dense] [W.Trimmed] [W.Monster] : ReturnsRetained W

end OAI.NumberTheory.BSD.RADCOM.Split
