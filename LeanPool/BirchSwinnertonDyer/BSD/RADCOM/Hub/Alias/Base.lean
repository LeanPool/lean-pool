/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Trim.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.Integral
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.FreeReplacement

/-!
# Aliasing principle

A strong map admits aliasing with triangle lift property over the generic
functor, comparison seen on bundles as well.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Alias

open Sheet

/-- Hypothesis class for the aliasing principle: a strong map factors through a trim cover with an
aliasing lift over `g`. -/
class Base : Prop where
  aliasing {V W : Coh} [V.Core] [W.Core] [V.Dense] [V.Trimmed]
      (H : Strong V W) :
    ∃ (D : Coh) (_ : D.Core) (_ : D.Dense) (_ : D.Trimmed)
      (r : Strong D V) (_ : r.Trim)
      (H' : Strong D W) (_ : H'.g.IsoFib)
      (α : (H.g.comp r.g).Trans H'.g),
      Map.IsAliasing α ∧
      ∀ A, D.Bundle A →
        W.Isom (H.c.ob (r.c.ob A)) (H'.c.ob A) (α.app (D.η.ob A))

end OAI.NumberTheory.BSD.RADCOM.Coh.Alias
