/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Cols
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Wt

/-! Typing for column operations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet}

namespace Arr
variable (f : C.Arr) (ι : Type*) [Finite ι]

open scoped Classical in
theorem cols_on : f.cols ι :ₒ f.src.cols ι ⟶ f.tgt.cols ι := ⟨rfl,rfl⟩

open scoped Classical in
@[simp, wt] theorem src_cols : (f.cols ι).src = f.src.cols ι := rfl
open scoped Classical in
@[simp, wt] theorem tgt_cols : (f.cols ι).tgt = f.tgt.cols ι := rfl

end Arr

namespace Ob

open scoped Classical in
attribute [wt] colsStack_total colsStack_part

variable (X Y : C.Ob) (ι κ : Type*) [Finite ι] [Finite κ]

open scoped Classical in
@[wt] theorem colsStack_part_apply (i : ι) : (X.colsStack ι).part i = X := rfl

section
variable (f : C.Arr)

open scoped Classical in
theorem colsMap_on : X.colsMap Y ι f :ₒ X.cols ι ⟶ Y.cols ι := ⟨rfl,rfl⟩

open scoped Classical in
@[simp, wt] theorem src_colsMap : (X.colsMap Y ι f).src = X.cols ι := rfl
open scoped Classical in
@[simp, wt] theorem tgt_colsMap : (X.colsMap Y ι f).tgt = Y.cols ι := rfl

end

section
variable {ι κ} {K : Type*} [Field K] [C.Linear K] (M : Matrix ι κ K) (f : ι → K)

open scoped Classical in
theorem mtrx_on : X.mtrx M :ₒ X.cols κ ⟶ X.cols ι := ⟨rfl,rfl⟩

open scoped Classical in
@[simp, wt] theorem src_mtrx : (X.mtrx M).src = X.cols κ := rfl
open scoped Classical in
@[simp, wt] theorem tgt_mtrx : (X.mtrx M).tgt = X.cols ι := rfl

open scoped Classical in
theorem col_on : X.col f :ₒ X ⟶ X.cols ι := ⟨rfl,rfl⟩

open scoped Classical in
@[simp, wt] theorem src_col : (X.col f).src = X := rfl
open scoped Classical in
@[simp, wt] theorem tgt_col : (X.col f).tgt = X.cols ι := rfl

open scoped Classical in
theorem row_on : X.row f :ₒ X.cols ι ⟶ X := ⟨rfl,rfl⟩

open scoped Classical in
@[simp, wt] theorem src_row : (X.row f).src = X.cols ι := rfl
open scoped Classical in
@[simp, wt] theorem tgt_row : (X.row f).tgt = X := rfl

end

variable [C.Tensor]

open scoped Classical in
theorem tensorJoin_on : X.tensorJoin Y ι κ :ₒ X.cols ι * Y.cols κ ⟶ (X * Y).cols (ι × κ) :=
    ⟨rfl,rfl⟩

open scoped Classical in
@[simp, wt] theorem src_tensorJoin : (X.tensorJoin Y ι κ).src = X.cols ι * Y.cols κ := rfl
open scoped Classical in
@[simp, wt] theorem tgt_tensorJoin : (X.tensorJoin Y ι κ).tgt = (X * Y).cols (ι × κ) := rfl

open scoped Classical in
theorem tensorJoinRight_on : X.tensorJoinRight Y ι :ₒ X.cols ι * Y ⟶ (X * Y).cols ι := ⟨rfl,rfl⟩

open scoped Classical in
@[simp, wt] theorem src_tensorJoinRight : (X.tensorJoinRight Y ι).src = X.cols ι * Y := rfl
open scoped Classical in
@[simp, wt] theorem tgt_tensorJoinRight : (X.tensorJoinRight Y ι).tgt = (X * Y).cols ι := rfl

open scoped Classical in
theorem tensorJoinLeft_on : X.tensorJoinLeft Y κ :ₒ X * Y.cols κ ⟶ (X * Y).cols κ := ⟨rfl,rfl⟩

open scoped Classical in
@[simp, wt] theorem src_tensorJoinLeft : (X.tensorJoinLeft Y κ).src = X * Y.cols κ := rfl
open scoped Classical in
@[simp, wt] theorem tgt_tensorJoinLeft : (X.tensorJoinLeft Y κ).tgt = (X * Y).cols κ := rfl

open scoped Classical in
@[wt] theorem rowsTensor_le_full [C.Rectangle] (U V : C.Cut) :
    X.rowsTensor Y ι κ U V ≤ ((X * Y).cols (ι × κ)).full :=
  (X.tensorJoin Y ι κ).map_le_full _

end Ob
end OAI.NumberTheory.BSD.RADCOM.Sheet
