/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SharedBinaryWindowBasisR512Row00
public import LeanPool.Freely290.SharedBinaryWindowBasisR512Row01
public import LeanPool.Freely290.SharedBinaryWindowBasisR512Row02
public import LeanPool.Freely290.SharedBinaryWindowBasisR512Row03
public import LeanPool.Freely290.SharedBinaryWindowBasisR512Row10
public import LeanPool.Freely290.SharedBinaryWindowBasisR512Row11
public import LeanPool.Freely290.SharedBinaryWindowBasisR512Row12
public import LeanPool.Freely290.SharedBinaryWindowBasisR512Row13

/-! # Shared binary window basis r512

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The packed integer data used for shared binary window basis r 512 words. -/
def sharedBinaryWindowBasisR512Words : Fin 2 → Fin 4 → ℕ :=
  ![![sharedBinaryWindowBasisR512Row00, sharedBinaryWindowBasisR512Row01,
      sharedBinaryWindowBasisR512Row02, sharedBinaryWindowBasisR512Row03],
    ![sharedBinaryWindowBasisR512Row10, sharedBinaryWindowBasisR512Row11,
      sharedBinaryWindowBasisR512Row12, sharedBinaryWindowBasisR512Row13]]

/-- The packed integer data used for shared binary window basis r 512. -/
def sharedBinaryWindowBasisR512 : BinaryWindowBasis
    where
  radius := 512
  word := sharedBinaryWindowBasisR512Words
  checked := by
    intro a b
    fin_cases a <;> fin_cases b
    · exact sharedBinaryWindowBasisR512Row00Sound
    · exact sharedBinaryWindowBasisR512Row01Sound
    · exact sharedBinaryWindowBasisR512Row02Sound
    · exact sharedBinaryWindowBasisR512Row03Sound
    · exact sharedBinaryWindowBasisR512Row10Sound
    · exact sharedBinaryWindowBasisR512Row11Sound
    · exact sharedBinaryWindowBasisR512Row12Sound
    · exact sharedBinaryWindowBasisR512Row13Sound

end Freely290
