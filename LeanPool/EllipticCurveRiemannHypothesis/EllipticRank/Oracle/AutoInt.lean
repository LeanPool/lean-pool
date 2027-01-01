/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Opack

/-!
# A tiny tactic for IsInternal

On transfer-friendly expressions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w

namespace AutoInt

variable {I J : Obj}

theorem of_spec {f : I → J} (h : ∃ g : I ⟶ᵢ J, ∀ i, f i = g i) :
    IsInternal f :=
  let ⟨g,h⟩ := h; ⟨g, funext h⟩

theorem solve {α β : Type*} (f : α → β) : ∃ g : α → β, ∀ i, f i = g i :=
  ⟨f, fun _ => rfl⟩

theorem of_pred {p : I → Prop} (h : IsInternal (fun i => truthData (p i))) :
    IsPredicate p :=
  (predicate_iff p).mpr h

end AutoInt

/-- Prove `IsInternal` or `IsPredicate` when the pointwise expression is
recognized by `standardize`. -/
scoped macro (name := isInternalTac) &"is_internal" : tactic =>
  `(tactic|
    (try with_reducible apply AutoInt.of_pred
     apply AutoInt.of_spec
     standardize
     exact AutoInt.solve _))

end OAI.NumberTheory.RankCircuits.NSA
