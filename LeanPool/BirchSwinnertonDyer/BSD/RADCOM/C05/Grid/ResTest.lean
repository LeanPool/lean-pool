/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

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
/-- A coefficient of a restriction test: zero, plus or minus. -/
inductive ResTest.Sign
  | zero
  | pos
  | neg
  deriving DecidableEq

open scoped Classical in
/-- Restriction test. -/
structure ResTest where
  /-- The finite index type of the source faces. -/
  α : Type
  /-- The finite index type of the target faces. -/
  β : Type
  [finite_α : Finite α]
  [finite_β : Finite β]
  /-- The face attached to each source index. -/
  src : α → Face
  /-- The face attached to each target index. -/
  tgt : β → Face
  /-- The matrix of signs from source indices to target indices. -/
  coef : β → α → ResTest.Sign

open scoped Classical in
attribute [instance] ResTest.finite_α ResTest.finite_β

namespace ResTest

variable (τ : ResTest)

open scoped Classical in
/-- The sources and targets of the test are nodes, and nonzero coefficients join refinements. -/
structure Valid (nodes : Face → Prop) : Prop where
  src (i) : nodes (τ.src i)
  tgt (j) : nodes (τ.tgt j)
  refines {j i} : τ.coef j i ≠ .zero → (τ.tgt j).Refines (τ.src i)

variable {T : Tower} {C : Sheet} (W : Grid T C) (A : HMat ℕ)

open scoped Classical in
/-- The stack of source objects of the test at width `A`. -/
def domain : C.Stack τ.α := stack (fun i => W.X (τ.src i) A)

open scoped Classical in
/-- The stack of target objects of the test at width `A`. -/
def range : C.Stack τ.β := stack (fun j => W.X (τ.tgt j) A)

open scoped Classical in
/-- The signed restriction arrow from source `i` to target `j`. -/
def entry (j : τ.β) (i : τ.α) : C.Arr :=
  match τ.coef j i with
  | .zero => (W.X (τ.src i) A).zero (W.X (τ.tgt j) A)
  | .pos => W.res (τ.src i) (τ.tgt j) A
  | .neg => -W.res (τ.src i) (τ.tgt j) A

open scoped Classical in
/-- The matrix of signed restrictions from the domain to the range. -/
def matrix : C.Arr :=
  (τ.domain W A).mat (τ.range W A) (τ.entry W A)

open scoped Classical in
/-- The kernel cut of the test matrix. -/
def ker : C.Cut := (τ.matrix W A).ker

open scoped Classical in
/-- The length of the kernel of the test matrix. -/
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
  /-- The restriction test used for scoring. -/
  test : ResTest
  /-- The width at which the test is evaluated. -/
  A : HMat ℕ
  /-- The real scale of the score. -/
  scale : ℝ
  /-- The real offset of the score. -/
  offset : ℝ

open scoped Classical in
/-- Score of grid of mass `m`. Intended for `m > 0`. -/
def ScoreTest.eval {T : Tower} {C : Sheet} [C.Length]
    (S : ScoreTest) (W : Grid T C) (m : ℝ) : ℝ :=
  S.scale * (S.test.len W S.A / m) + S.offset

end OAI.NumberTheory.BSD.RADCOM.C05
