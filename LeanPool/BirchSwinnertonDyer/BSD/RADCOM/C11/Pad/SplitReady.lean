/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Pad.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Chart.Collect
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Tensors
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Split
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.Shape
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Split-readiness

The hypothesis for constructing a pad.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Realize
open Sheet Diag

variable {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
  {W T D : Coh} [W.Here] [T.Strict] {G : QGroup} {Φ : CoreAction W G}
  {F : W.Strong T} {L : Joint U T D} {P : Type}

/-- Every cut distinguished by `R` is regular for the amplified word object of the realization. -/
def Regular (r : Realize G F L P) (X : D.G.Ob) (R : Distinguish X) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (m : I → WaveMode G ι P) (A : (X.word I).Col),
    ∀ ⦃x⦄, R I A x → D.Reg (D.amp A (r.wordObj m)) x

/-- Split-readiness along finite stack `s`:
all modes have direct-sum decompositions; V-modes in addition have
readiness on parts, with common shift plus additive constants;
distinguished cuts split along corresponding word-stack cells.

Use alongside `Valid` and `Regular`. -/
structure SplitReady (r : Realize G F L P) (M : Rig F L Φ)
    {γ : Type} [Finite γ] (s : D.G.Stack γ) (R : Distinguish s.total) : Prop where
  h (m : WaveMode G ι P) : WaveCfg.IsH m → ∃ a, D.Stable s a (r.obj m)
  v (p) : ∃ (Q : γ → Pack F L) (A : γ → ZSeq G ι → D.C.Ob)
      (c : ι → ℝ) (d : γ → ℝ),
    Pack.Stable s Q r.blank ∧
    (∀ z, D.Stable s (fun i => A i z) (r.V p z)) ∧
    (∀ i, M.Ready (fun t => c t + d i) (Q i) (A i))
  split (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (A : (s.total.word I).Col) {x} :
    R I A x → (A.collect (s.word I) rfl).Split x

end OAI.NumberTheory.BSD.RADCOM.Realize
