/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Section.GammaDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.PriceDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pressure.CapDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Core
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.SectionTask
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.Section

/-! # Consequences of `SectionDiagTheory` -/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR Filter

variable {W : Coh} {G : QGroup}

theorem Rotor.section_diag [W.Core] [W.Scaled]
    (R : Rotor W G) [R.Law] [R.HasTapes] : R.SectionDiag :=
  C08.SectionDiagTheory.section_diag R

end OAI.NumberTheory.BSD.RADCOM
