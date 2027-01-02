/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Canon
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Linear.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs

/-! Finite column objects (powers). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}

namespace Ob

open scoped Classical in
/-- Stack structure of finite column object. -/
@[implicit_reducible] def colsStack (X : C.Ob) (ι : Type*) [Finite ι] : C.Stack ι := stack fun _ =>
    X

open scoped Classical in
/-- Object of columns indexed by ι with values in X. -/
def cols (X : C.Ob) (ι : Type*) [Finite ι] : C.Ob := (X.colsStack ι).total

variable [Finite ι] [Finite κ]

open scoped Classical in
@[simp] theorem colsStack_total (X : C.Ob) : (X.colsStack ι).total = X.cols ι := rfl
open scoped Classical in
@[simp] theorem colsStack_part (X : C.Ob) : (X.colsStack ι).part = fun _ => X := rfl

open scoped Classical in
/-- Action of an arrow on columns, typed explicitly. -/
def colsMap (X Y : C.Ob) (ι : Type*) [Finite ι] (f : C.Arr) : C.Arr :=
  (X.colsStack ι).diag (Y.colsStack ι) fun _ => f

open scoped Classical in
/-- Action of an arrow on columns. -/
def _root_.OAI.NumberTheory.BSD.RADCOM.Sheet.Arr.cols (f : C.Arr) (ι : Type*) [Finite ι] : C.Arr :=
  f.src.colsMap f.tgt ι f

section Scalar

variable {K : Type*} [Field K] [C.Linear K]

open scoped Classical in
/-- Matrix action on columns. -/
def mtrx (X : C.Ob) (M : Matrix ι κ K) : C.Arr :=
  (X.colsStack κ).mat (X.colsStack ι) fun i j => X.sca (M i j)

open scoped Classical in
/-- Row acting on columns. -/
def row (X : C.Ob) (f : ι → K) : C.Arr :=
  (X.colsStack ι).desc X fun i => X.sca (f i)

open scoped Classical in
/-- Column acting from X to columns. -/
def col (X : C.Ob) (f : ι → K) : C.Arr :=
  (X.colsStack ι).lift X fun i => X.sca (f i)

end Scalar

variable [C.Tensor]

open scoped Classical in
/-- Identify tensor product of two column objects with columns of a tensor product. -/
def tensorJoin (X Y : C.Ob) (ι κ : Type*) [Finite ι] [Finite κ] : C.Arr :=
  ((X * Y).colsStack (ι × κ)).lift (X.cols ι * Y.cols κ)
    fun i => (X.colsStack ι).pr i.1 * (Y.colsStack κ).pr i.2

open scoped Classical in
/-- Identify tensor product of a column object and a single object with columns of
a tensor product. -/
def tensorJoinRight (X Y : C.Ob) (ι : Type*) [Finite ι] : C.Arr :=
  ((X * Y).colsStack ι).lift (X.cols ι * Y)
    fun i => (X.colsStack ι).pr i * Y.id

open scoped Classical in
/-- The arrow from `X * Y.cols κ` into the power of `X * Y`, with components `id * pr i`. -/
def tensorJoinLeft (X Y : C.Ob) (κ : Type*) [Finite κ] : C.Arr :=
  ((X * Y).colsStack κ).lift (X * Y.cols κ)
    fun i => X.id * (Y.colsStack κ).pr i

open scoped Classical in
/-- Tensor two cuts on columns, realizing the product on `(X * Y).cols (ι × κ)`. -/
def rowsTensor [C.Rectangle] (X Y : C.Ob) (ι κ : Type*) [Finite ι] [Finite κ]
    (U V : C.Cut) : C.Cut :=
  (X.tensorJoin Y ι κ).map (U * V)

end Ob

end OAI.NumberTheory.BSD.RADCOM.Sheet
