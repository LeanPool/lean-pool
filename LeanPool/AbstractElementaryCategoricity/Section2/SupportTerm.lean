/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import Mathlib.Order.Fin.Basic

/-! # Support term -/

@[expose] public section

namespace AEC
section

universe u

/-- A term in an order presentation: one label of positive finite arity, applied to a
strictly increasing finite list of positions from the index order. -/
@[ext]
structure SupportTerm (lab : Type u) (arity : lab → ℕ) (I : Type u) [LinearOrder I] where
  /-- The label specifying the arity and interpretation of this order term. -/
  label : lab
  /-- The positions in the order at which the label is evaluated. -/
  pos : Fin (arity label) → I
  increasing : StrictMono pos

theorem SupportTerm.ext_of_label_eq {lab : Type u} {arity : lab → ℕ} {I : Type u} [LinearOrder I]
    {t s : SupportTerm lab arity I} (h : t.label = s.label)
    (hpos : ∀ (a : Fin (arity t.label)),
      t.pos a = s.pos (Fin.cast (congrArg arity h) a)) : t = s := by
  rcases t with ⟨l₁, p₁, m₁⟩
  rcases s with ⟨l₂, p₂, m₂⟩
  dsimp at h
  subst h
  have : p₁ = p₂ := funext fun a => by simpa using hpos a
  subst this
  rfl

end
end AEC
