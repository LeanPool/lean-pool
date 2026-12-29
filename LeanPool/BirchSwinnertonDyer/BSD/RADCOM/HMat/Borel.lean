/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Analysis
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Borel algebra on quaternionic Hermitian matrices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.HMat

instance {ι : Type} : MeasurableSpace (HMat ι) := borel _

instance {ι : Type} : BorelSpace (HMat ι) := ⟨rfl⟩

end OAI.NumberTheory.BSD.RADCOM.HMat
