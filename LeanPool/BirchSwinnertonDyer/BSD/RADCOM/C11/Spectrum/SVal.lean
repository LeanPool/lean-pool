/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Spectrum.Mass
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.GVal.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Borel
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MatrixMeasurable

/-!
# Spectral values

The joint value of mass and grade.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.C11

abbrev SVal (I : Type) := Mass I × (I → GVal)

end OAI.NumberTheory.BSD.RADCOM.C11
