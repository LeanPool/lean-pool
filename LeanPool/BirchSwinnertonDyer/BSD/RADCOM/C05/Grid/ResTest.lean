/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Canon
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length

/-!
# Restriction tests

A finite matrix test at a single width: kernel of signed restrictions.
Used for the score and for approximating volumes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet

open scoped Classical in
inductive ResTest.Sign
  | zero
  | pos
  | neg
  deriving DecidableEq

open scoped Classical in
/-- Restriction test. -/
structure ResTest where
  α : Type
  β : Type
  [finite_α : Finite α]
  [finite_β : Finite β]
  src : α → Face
  tgt : β → Face
  coef : β → α → ResTest.Sign

open scoped Classical in
attribute [instance] ResTest.finite_α ResTest.finite_β

namespace ResTest

variable (τ : ResTest)

open scoped Classical in
structure Valid (nodes : Face → Prop) : Prop where
  src (i) : nodes (τ.src i)
  tgt (j) : nodes (τ.tgt j)
  refines {j i} : τ.coef j i ≠ .zero → (τ.tgt j).Refines (τ.src i)

variable {T : Tower} {C : Sheet} (W : Grid T C) (A : HMat ℕ)

open scoped Classical in
def domain : C.Stack τ.α := stack (fun i => W.X (τ.src i) A)

open scoped Classical in
def range : C.Stack τ.β := stack (fun j => W.X (τ.tgt j) A)

open scoped Classical in
def entry (j : τ.β) (i : τ.α) : C.Arr :=
  match τ.coef j i with
  | .zero => (W.X (τ.src i) A).zero (W.X (τ.tgt j) A)
  | .pos => W.res (τ.src i) (τ.tgt j) A
  | .neg => -W.res (τ.src i) (τ.tgt j) A

open scoped Classical in
def matrix : C.Arr :=
  (τ.domain W A).mat (τ.range W A) (τ.entry W A)

open scoped Classical in
def ker : C.Cut := (τ.matrix W A).ker

open scoped Classical in
def len [C.Length] : ℝ := OAI.NumberTheory.HeckeWeil.AR.len (τ.ker W A)

open scoped Classical in
/-- Freeze by adjoining a face on the left. -/
def freeze (F : Face) : ResTest :=
  { τ with src := fun i => F ∪ τ.src i, tgt := fun j => F ∪ τ.tgt j }

open scoped Classical in
theorem len_freeze [C.Length] (F : Face) (B : HMat ℕ) :
    τ.len (W.freeze F B) A = (τ.freeze F).len W (B + A) := rfl

end ResTest

open scoped Classical in
/-- A test with scale and offset, to score a grid. -/
structure ScoreTest where
  test : ResTest
  A : HMat ℕ
  scale : ℝ
  offset : ℝ

open scoped Classical in
/-- Score of grid of mass `m`. Intended for `m > 0`. -/
def ScoreTest.eval {T : Tower} {C : Sheet} [C.Length]
    (S : ScoreTest) (W : Grid T C) (m : ℝ) : ℝ :=
  S.scale * (S.test.len W S.A / m) + S.offset

end OAI.NumberTheory.BSD.RADCOM.C05
