/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Actual.Room
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NeutralLinear
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! Scalar linearity instances for the Room limit kit. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Room
open Sheet

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (r : Room W G a)
    (K : Type) [Field K] [W.N.Linear K]

instance : r.limit.N.Linear K :=
  inferInstanceAs ((UP NW.ul fun _ => W.N).Linear K)

instance [W.N.Compatible K] : r.limit.N.Compatible K :=
  inferInstanceAs ((UP NW.ul fun _ => W.N).Compatible K)

end OAI.NumberTheory.BSD.RADCOM.C10.Room
