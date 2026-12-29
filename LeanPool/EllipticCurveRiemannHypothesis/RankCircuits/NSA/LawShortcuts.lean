/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Law

/-!
# Shortcut instances for laws on functions of several arguments

Each instance here is the iterated function instance of `Law`. Finding it in one step keeps
instance search small for operations with many or higher-order arguments.
-/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.NSA

variable {α β γ δ : Type*} {ε : Type*} {S T U V W : Space}

instance (priority := 1100) law₂ [Law α S] [Law β T] [Law γ U] :
    Law (α → β → γ) (S.hom (T.hom U)) := inferInstance

instance (priority := 1200) law₃ [Law α S] [Law β T] [Law γ U] [Law δ V] :
    Law (α → β → γ → δ) (S.hom (T.hom (U.hom V))) := inferInstance

instance (priority := 1300) law₄ [Law α S] [Law β T] [Law γ U] [Law δ V] [Law ε W] :
    Law (α → β → γ → δ → ε) (S.hom (T.hom (U.hom (V.hom W)))) := inferInstance

instance (priority := 1250) lawProof₂ {p q : Prop} [Law ε W] :
    Law (p → q → ε) ((trivialSpace Unit).hom ((trivialSpace Unit).hom W)) := inferInstance

instance (priority := 1350) lawProof₄ {p q r s : Prop} [Law ε W] :
    Law (p → q → r → s → ε) ((trivialSpace Unit).hom ((trivialSpace Unit).hom
      ((trivialSpace Unit).hom ((trivialSpace Unit).hom W)))) := inferInstance

end OAI.NumberTheory.RankCircuits.NSA
