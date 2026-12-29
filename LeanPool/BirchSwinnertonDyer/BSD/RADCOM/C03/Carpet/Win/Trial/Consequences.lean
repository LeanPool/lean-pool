/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Carpet.Win.Milestones
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Carpet.Win.Trial
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Carpet.Win.Conditioning
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Carpet.Win.Existence
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Carpet.Win.Peeling

/-! # Consequences of `Conditioning`, `Existence`, `Peeling` -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open OAI.NumberTheory.HeckeWeil.AR

variable {S : Studio} {P : Carpet S} {σ : Setup P}
variable {A B C : S.Obj}

namespace Ballot
variable (W : Ballot σ)

namespace Sharp
variable {W} (hw : W.Sharp)
include hw

end Sharp

end Ballot

namespace Win

/-- Assembly of conditioning theorem from milestones. -/
instance theory : Theory := by
  constructor
  intro S' P' N h
  obtain ⟨W, hw⟩ := Existence.winner (Setup.mk N h)
  have prod := Conditioning.product W hw
  obtain ⟨grid, upper⟩ := Peeling.peel _ prod
  exact ⟨W.Q, W.input hw.zero prod.toPure grid hw.dense_reg, upper, W.e, W.better⟩

end Win

end OAI.NumberTheory.BSD.RADCOM.Carpet
