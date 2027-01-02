/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Label.SheetDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Word

/-!
# Word label

The word law is product without normalization.
Use with multiplicative length, completeness and standard Borel target.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Label
open Sheet

variable {C : Sheet} [C.Length] [C.Ranked] [C.Tensor]
variable {α : Type*} [MeasurableSpace α] [Nonempty α] {X : C.Ob}

/-- The product label on the word object, without normalization. -/
def power (L : Label X.End α) (I : Type) [Fintype I] :
    Label (X.word I).End (I → α) :=
  pick (fun J => ∀ E : I → Set α, (∀ i, MeasurableSet (E i)) →
    J.proj (Set.pi Set.univ E) = Finset.univ.ten (fun i => L.proj (E i)))
    (fun _ => inferInstance)

end OAI.NumberTheory.BSD.RADCOM.Label
