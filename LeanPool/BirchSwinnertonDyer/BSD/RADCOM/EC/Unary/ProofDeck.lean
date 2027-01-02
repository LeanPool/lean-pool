/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Positive
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Shift
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Inj
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Detect
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Const

/-! Deck conclusions via positivity, LES and density. -/

public section

namespace OAI.NumberTheory.BSD.RADCOM
open CategoryTheory AG AG.Space UnaryAux

/-- Cohomological input: embedding and degree shifting. -/
class UnaryShifts : Prop where
  pi {ι : Type} [Fintype ι] (E : ι → Curve) {F : Type} [Field F] [IsAlgClosed F]
    [∀ i, (E i).Smooth F] {n : ℤ} (hn : (n:F) ≠ 0) :
    Shifts (n • 𝟙 _) (box (fun i => (E i).theta F))

end OAI.NumberTheory.BSD.RADCOM
