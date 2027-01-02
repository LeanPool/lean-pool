/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Casting.AssemblyTask
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Casting.Fusion

/-! # Assembly of the symbolic carpet -/

namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting

public instance assembly : Assembly := by
  constructor
  intro P ν S m
  let c : Loom :=
    { P := P
      ν := ν
      S := S
      g := m.grading
      pol := ⟨fun _ _ => ⟨m.gen ..⟩⟩
      loc v := ⟨fun _ _ => ⟨m.loc v _ _⟩⟩
      robust := m.robust
      trimmed := m.trimmed }
  exact ⟨c.studio,c.carpet,c.drawing,c.pattern⟩

end OAI.NumberTheory.BSD.RADCOM.C03.Casting
