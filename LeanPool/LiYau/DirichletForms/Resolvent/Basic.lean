/-
Copyright (c) 2026 Yuka Ota. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuka Ota
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.DirichletForms.Forms.Closed

/-!
# Variational resolvent

The variational equation is stated independently of the construction of the
resolvent. Existence, uniqueness and boundedness are subsequent milestones.
-/

@[expose] public section

namespace DirichletForms.SymmetricForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The weak equation defining the α-resolvent at f. -/
def IsResolventSolution (E : SymmetricForm H) (α : ℝ) (f : H) (u : E.domain) : Prop :=
  ∀ v : E.domain, E.shifted α u v = inner ℝ f (v : H)

/-- A candidate family satisfies the weak resolvent equation at positive α. -/
def IsResolventFamily (E : SymmetricForm H) (G : ℝ → H → E.domain) : Prop :=
  ∀ α : ℝ, 0 < α → ∀ f : H, E.IsResolventSolution α f (G α f)

end DirichletForms.SymmetricForm
