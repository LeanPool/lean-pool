/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Diagram.Linear
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Linear.Tower

/-! # Towers of diagram categories -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Rack

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    {C : Sheet} [C.Ab] [C.Linear K] [C.Linear L] [C.Tower K L]
    {N : Net} {P : C.Table N → Prop}

instance (R : Rack P) : R.cat.Tower K L where
  sca X a := R.faithful (by constructor <;> simp) fun i => by
    rw [pt_sca, pt_sca, Tower.sca]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Rack
