/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.QMat.Analysis
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Canonical measurable space on quaternion matrices. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.QMat

variable {ι κ : Type}

instance : MeasurableSpace (QMat ι κ) := borel _

instance : BorelSpace (QMat ι κ) := ⟨rfl⟩

end OAI.NumberTheory.BSD.RADCOM.QMat
