/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SharedBinaryWindowBasisR1024Row00
public import LeanPool.Freely290.SharedBinaryWindowBasisR1024Row01
public import LeanPool.Freely290.SharedBinaryWindowBasisR1024Row02
public import LeanPool.Freely290.SharedBinaryWindowBasisR1024Row03
public import LeanPool.Freely290.SharedBinaryWindowBasisR1024Row10
public import LeanPool.Freely290.SharedBinaryWindowBasisR1024Row11
public import LeanPool.Freely290.SharedBinaryWindowBasisR1024Row12
public import LeanPool.Freely290.SharedBinaryWindowBasisR1024Row13

/-! # Shared binary window basis r1024

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The packed integer data used for shared binary window basis r 1024 words. -/
def sharedBinaryWindowBasisR1024Words : Fin 2 → Fin 4 → ℕ :=
  ![![sharedBinaryWindowBasisR1024Row00, sharedBinaryWindowBasisR1024Row01,
      sharedBinaryWindowBasisR1024Row02, sharedBinaryWindowBasisR1024Row03],
    ![sharedBinaryWindowBasisR1024Row10, sharedBinaryWindowBasisR1024Row11,
      sharedBinaryWindowBasisR1024Row12, sharedBinaryWindowBasisR1024Row13]]

/-- The packed integer data used for shared binary window basis r 1024. -/
def sharedBinaryWindowBasisR1024 : BinaryWindowBasis
    where
  radius := 1024
  word := sharedBinaryWindowBasisR1024Words
  checked := by
    intro a b
    fin_cases a <;> fin_cases b
    · exact sharedBinaryWindowBasisR1024Row00Sound
    · exact sharedBinaryWindowBasisR1024Row01Sound
    · exact sharedBinaryWindowBasisR1024Row02Sound
    · exact sharedBinaryWindowBasisR1024Row03Sound
    · exact sharedBinaryWindowBasisR1024Row10Sound
    · exact sharedBinaryWindowBasisR1024Row11Sound
    · exact sharedBinaryWindowBasisR1024Row12Sound
    · exact sharedBinaryWindowBasisR1024Row13Sound

end Freely290
