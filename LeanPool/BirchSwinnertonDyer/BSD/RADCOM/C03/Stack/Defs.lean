/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Defs

/-!
# Stacks of bundles in an arithmetic category

* `Coh.Form A X`: A is a bundle over X.
* `Coh.Stable s a A`: bundle A over the total of a generic stack s,
  a family of bundles a over the parts, with decomposition arrows integral.
* `Coh.total s a`: intended bundle over the total; on matching input
  in a strict category this satisfies Stable and is unique.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable (W : Coh)

/-- `A` is a bundle whose image under `η` is `X`. -/
structure Form (A : W.C.Ob) (X : W.G.Ob) : Prop where
  bundle : W.Bundle A
  eta : W.η.ob A = X

lemma Bundle.form {W} {A} (h : Bundle W A) : Form W A (W.η.ob A) := ⟨h, rfl⟩

variable {ι : Type*} [Finite ι]

/-- `A` is a bundle over the stack total with integral inclusions and projections of the part
bundles. -/
structure Stable (s : W.G.Stack ι) (a : ι → W.C.Ob) (A : W.C.Ob) :
    Prop extends W.Form A s.total where
  part (i) : W.Form (a i) (s.part i)
  inc (i) : W.Integral (a i) A (s.inc i)
  pr (i) : W.Integral A (a i) (s.pr i)

/-- A chosen object satisfying `Stable` for the stack `s` and family `a`. -/
def total (s : W.G.Stack ι) (a : ι → W.C.Ob) : W.C.Ob :=
  have : Nonempty W.C.Ob := ⟨0⟩
  Classical.epsilon (W.Stable s a)

end OAI.NumberTheory.BSD.RADCOM.Coh
