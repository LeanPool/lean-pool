/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Drum.External
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Drum.Lifting
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Drum.Optic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Drum.Wave

/-! # Consequences of `TapeComparison` -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Sheet Coh Filter

variable {W : Coh} [W.Here] (D : Drum W)

theorem Good.optic {D : Drum W} (h : D.Good) {d} (hd : 0 < d) :
    D.WaveProps d :=
  TapeComparison.props h hd

end OAI.NumberTheory.BSD.RADCOM.C14.Drum
