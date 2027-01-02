/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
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

/-- The joint spectral value of a mass and a grade for each index. -/
abbrev SVal (I : Type) := Mass I × (I → GVal)

instance {I : Type} [Finite I] : BorelSpace (SVal I) := by
  have : BorelSpace (Mass I) := Pi.borelSpace
  have : BorelSpace (I → GVal) := Pi.borelSpace
  have : SecondCountableTopology (I → GVal) := inferInstance
  exact Prod.borelSpace

instance {I : Type} [Finite I] : StandardBorelSpace (SVal I) := by
  have : StandardBorelSpace (Mass I) := inferInstance
  have : StandardBorelSpace (I → GVal) := inferInstance
  exact StandardBorelSpace.prod

end OAI.NumberTheory.BSD.RADCOM.C11
