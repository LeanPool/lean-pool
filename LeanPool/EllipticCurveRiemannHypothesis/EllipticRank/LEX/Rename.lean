/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.DeskTheory.Symmetry

/-! Context reindexing from desk tuples. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow.Ctx
variable {F : Flow}

/-- An equivalence of context indices preserving desks. -/
structure Rename (c d : Ctx F) where
  /-- The equivalence between the context indices of `c` and `d`, preserving desks. -/
  key : c.I ≃ d.I
  agrees (i) : c.desk i = d.desk (key i)

namespace Rename
variable {c d : Ctx F} (R : Rename c d)

/-- The equivalence of sample spaces induced by a context renaming. -/
def send : c.Ω ≃ d.Ω :=
  (c.symbols.trans ((Equiv.piCongrRight
      (fun i => Equiv.cast (congrArg F.Sym (R.agrees i)))).trans
      (Equiv.piCongrLeft (fun j => F.Sym (d.desk j)) R.key))).trans
    d.symbols.symm

lemma apply (i : c.I) (x : c.Ω) :
    cast (congrArg F.Sym (R.agrees i)) (c.sym i x) = d.sym (R.key i) (R.send x) := by
  rw [send, sym, sym, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.trans_apply, Equiv.trans_apply, Equiv.piCongrLeft_apply_apply]
  rfl

lemma symm_apply (i : c.I) (y : d.Ω) :
    c.sym i (R.send.symm y) =
    cast (congrArg F.Sym (R.agrees i)).symm (d.sym (R.key i) y) := by
  obtain ⟨x,rfl⟩ := R.send.surjective y
  rw [← R.apply, Equiv.symm_apply_apply, cast_cast, cast_eq]

open DeskTheory DeskTheory.Proof
variable {K : Type} [Field K] [NumberField K] {S : Scene}
  {C : Config.Costs S K} {k : Kit C}
  {c d : Ctx k.flow}

lemma reindex (R : Rename c d) (v s t) :
    c.Q v (s ∘ R.key) (t.pull R.send) = d.Q v s t :=
  Kit.reindex c d R.key R.send R.agrees R.apply ..

lemma reindex_symm (R : Rename c d) (v s t) :
    d.Q v s (t.pull R.send.symm) = c.Q v (s ∘ R.key) t := by
  rw [← R.reindex, Test.pull_pull, Equiv.symm_comp_self, Test.pull_id]

lemma iso (R : Rename c d) (s) :
    (Kit.rig c (s ∘ R.key)).Iso (Kit.rig d s) R.send
      (Kit.indexLabel c d R.key R.agrees) :=
  Kit.reindex_iso c d R.key R.send R.agrees R.apply s

end Rename
end OAI.NumberTheory.RankCircuits.Flow.Ctx
