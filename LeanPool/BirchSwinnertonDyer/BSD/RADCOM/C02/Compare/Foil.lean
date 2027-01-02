/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Fan.Base
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.TPM.Defs
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spectrum.Action

/-! # Spectral frame of a Deck (Fan Base) -/

@[expose] public noncomputable section

open OAI.NumberTheory.RankCircuits

namespace OAI.NumberTheory.BSD.RADCOM.TPM

/-- The spectral frame of a deck over `Fan.E`, with apartment `D.a`. -/
abbrev Deck.frm (D : Deck Fan.E) : Spectrum.Frame D.S where
  E := Fan.E
  apt := D.a

end OAI.NumberTheory.BSD.RADCOM.TPM
