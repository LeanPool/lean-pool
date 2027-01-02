/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Casting.Pattern
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Casting.Grading
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Window.Glass
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.StageRef.Typed
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Casting.AssemblyTask
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Window.Exact.Representation
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Casting.Assembly
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.StageRef.Grid
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.CutProof
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Recognition

/-! # Consequences of `Assembly` -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting

open OAI.NumberTheory.HeckeWeil AR G C02

variable {We : Type} {ν : We → ℝ}

instance patternTheory :
    PatternTheory where
  produce S h := Assembly.produce (materialExists S h).some

end OAI.NumberTheory.BSD.RADCOM.C03.Casting
