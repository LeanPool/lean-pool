/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.NF
public import Mathlib.FieldTheory.Galois.Basic

/-! Galois envelope in `OAI.NumberTheory.BSD.RADCOM.NF`. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.NF

open IntermediateField

/-- The normal closure of `K` over `ℚ` inside `KB`. -/
def galoisEnv (K : NF) : NF :=
  ⟨normalClosure ℚ K KB, inferInstance⟩

instance (K : NF) : IsGalois ℚ K.galoisEnv :=
  IsGalois.normalClosure ℚ K KB

theorem le_galoisEnv (K : NF) : K ≤ K.galoisEnv :=
  le_normalClosure K.field

theorem galoisEnv_eq (K : NF) [hK : Normal ℚ K] : K.galoisEnv = K :=
  field_injective (@normalClosure_of_normal _ _ _ _ _ K.field hK)

theorem galoisEnv_mono : Monotone galoisEnv :=
  fun K L h => normalClosure_mono K.field L.field h

end OAI.NumberTheory.BSD.RADCOM.NF
