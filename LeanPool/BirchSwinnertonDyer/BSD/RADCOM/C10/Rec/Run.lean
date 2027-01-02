/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Stage.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.Reading

/-! # Runs: indexed families of stages with evaluations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10
open OAI.NumberTheory.HeckeWeil.AR

/-- A run: an indexed family of stages, each with an evaluation of its templates into `L`. -/
structure Run (s : Kit) (Ω : Samples) {D C : Type} (col : D → C) (L : Type*) where
  /-- The index type of the run. -/
  Idx : Type 1
  /-- The stage at each index. -/
  stage : Idx → Stage s Ω col
  /-- The evaluation of each stage's templates into `L`. -/
  eval (i : Idx) : (stage i).Tpl → L

namespace Run

variable {s : Kit} {Ω : Samples} {D C : Type} {col : D → C} {L : Type*}
variable (r : Run s Ω col L)

/-- The property that `A` is the value of some template at some stage. -/
def Realized (A : L) : Prop := ∃ i t, r.eval i t = A

/-- The property that the extension `e` preserves evaluations. -/
def Fits (i j : r.Idx) (e : (r.stage i).Ext (r.stage j)) : Prop :=
  ∀ t, r.eval j (e.lift t) = r.eval i t

/-- The preorder on indices: some evaluation-preserving extension exists. -/
def Le (i j : r.Idx) : Prop := ∃ e, r.Fits i j e

/-- Realizations into the ambient reading. -/
structure Base [ValLat L] [OrderBot L] [TopologicalSpace L]
    (R : Reading D L) (host : L) : Prop extends R.Input host where
  nonempty : Nonempty r.Idx
  directed : ∀ i j, ∃ k, r.Le i k ∧ r.Le j k
  cofinal : ∀ (i) {T : Stage s Ω col} (e : (r.stage i).Ext T),
    ∃ j, ∃ f : T.Ext (r.stage j), r.Fits i j (e.trans f)
  bot : ∀ i, r.eval i ⊥ = ⊥
  top : ∀ i, r.eval i ⊤ = host
  inf : ∀ i t u, r.eval i (t ⊓ u) = r.eval i t ⊓ r.eval i u
  sup : ∀ i t u, r.eval i (t ⊔ u) = r.eval i t ⊔ r.eval i u
  rank : ∀ i t, len (r.eval i t) = (r.stage i).ρ 0 t
  visible : ∀ i t, R.Visible (r.eval i t)
  dense : ∀ ⦃A⦄, R.Visible A → A ∈ closure {B | r.Realized B}

end Run
end OAI.NumberTheory.BSD.RADCOM.C10
