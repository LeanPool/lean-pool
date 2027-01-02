/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Strong.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.ActionDefs

/-! # Persistence definitions -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Strong

variable {G : QGroup} {W V : Coh} [W.Strict] [V.Strict]

/-- Compatibility of the actions under strong map. -/
structure PreserveCore (F : Strong W V)
    (Φ : CoreAction W G) (Ψ : CoreAction V G) : Prop where
  orbit {A x} : Φ.Orbit A x → Ψ.Orbit (F.c.ob A) (fun z => F.g.cut (x z))
  core {A X} : Φ.Core A X → Ψ.Core (F.c.ob A) (F.g.cut X)
  code {A X} : Φ.Code A X → Ψ.Code (F.c.ob A) (F.g.cut X)
  tr {A X} : Φ.Core A X → ∀ z,
    Ψ.tr (F.c.ob A) (F.g.cut X) z = F.g.cut (Φ.tr A X z)

end OAI.NumberTheory.BSD.RADCOM.Coh.Strong
