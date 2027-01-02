/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.ColsBasic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Sigma
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Compare

/-! Flattening columns of columns. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet}

namespace Ob

variable (X Y : C.Ob) (ι κ : Type*) [Finite ι] [Finite κ]

open scoped Classical in
/-- Flat stack structure on the columns of columns. -/
@[implicit_reducible] def colsPair : C.Stack (ι × κ) :=
  ((X.cols κ).colsStack ι).prod (fun _ => X.colsStack κ) (fun _ => rfl)

open scoped Classical in
@[simp, wt] theorem colsPair_total : (X.colsPair ι κ).total = (X.cols κ).cols ι := rfl
open scoped Classical in
@[simp, wt] theorem colsPair_part (p) : (X.colsPair ι κ).part p = X := rfl

open scoped Classical in
theorem colsPair_inc (p) :
    (X.colsPair ι κ).inc p = ((X.cols κ).colsStack ι).inc p.1 ⊚ (X.colsStack κ).inc p.2 := rfl

open scoped Classical in
theorem colsPair_pr (p) :
    (X.colsPair ι κ).pr p = (X.colsStack κ).pr p.2 ⊚ ((X.cols κ).colsStack ι).pr p.1 := rfl

open scoped Classical in
/-- Flatten columns of columns. -/
def colsJoin : C.Arr :=
  (X.colsPair ι κ).compare (X.colsStack (ι × κ))

open scoped Classical in
theorem colsJoin_on : X.colsJoin ι κ :ₒ (X.cols κ).cols ι ⟶ X.cols (ι × κ) := ⟨rfl,rfl⟩

open scoped Classical in
@[simp, wt] theorem src_colsJoin : (X.colsJoin ι κ).src = (X.cols κ).cols ι := rfl
open scoped Classical in
@[simp, wt] theorem tgt_colsJoin : (X.colsJoin ι κ).tgt = X.cols (ι × κ) := rfl

open scoped Classical in
@[simp, wt] theorem iso_colsJoin : (X.colsJoin ι κ).Iso :=
  (X.colsPair ι κ).iso_compare _ rfl

open scoped Classical in
theorem colsJoin_inc (i : ι) (j : κ) :
    X.colsJoin ι κ ⊚ ((X.cols κ).colsStack ι).inc i ⊚ (X.colsStack κ).inc j =
      (X.colsStack (ι × κ)).inc (i,j) :=
  (X.colsPair ι κ).compare_inc (X.colsStack _) rfl (i,j)

open scoped Classical in
theorem pr_colsJoin (p) :
    (X.colsStack (ι × κ)).pr p ⊚ X.colsJoin ι κ =
      (X.colsStack κ).pr p.2 ⊚ ((X.cols κ).colsStack ι).pr p.1 :=
  (X.colsPair ι κ).pr_compare (X.colsStack _) rfl p

open scoped Classical in
theorem colsJoin_colsMap (f : C.Arr) :
    Y.colsJoin ι κ ⊚ (X.cols κ).colsMap (Y.cols κ) ι (X.colsMap Y κ f) =
      X.colsMap Y (ι × κ) f ⊚ X.colsJoin ι κ := by
  have h := (X.colsPair ι κ).compare_diag (X.colsStack _) (Y.colsPair ι κ)
    (Y.colsStack _) rfl rfl (fun _ => f)
  have e := Stack.prod_diag ((X.cols κ).colsStack ι) (fun _ => X.colsStack κ) (fun _ => rfl)
    ((Y.cols κ).colsStack ι) (fun _ => Y.colsStack κ) (fun _ => rfl) (fun _ => f)
  exact (congrArg (Y.colsJoin ι κ ⊚ ·) e).symm.trans h

open scoped Classical in
theorem colsJoin_cols {f : C.Arr} (h : f :ₒ X ⟶ Y) :
    Y.colsJoin ι κ ⊚ (f.cols κ).cols ι = f.cols (ι × κ) ⊚ X.colsJoin ι κ := by
  rw [Arr.cols_eq ι (h.cols κ), Arr.cols_eq κ h, Arr.cols_eq (ι × κ) h,
    X.colsJoin_colsMap Y]

open scoped Classical in
theorem map_colsJoin_box (U : ι × κ → C.Cut) :
    (X.colsJoin ι κ).map
      (((X.cols κ).colsStack ι).box fun i => (X.colsStack κ).box fun j => U (i,j)) =
        (X.colsStack (ι × κ)).box U := by
  have h := (X.colsPair ι κ).map_compare_box (X.colsStack _) rfl U
  have e := Stack.prod_box ((X.cols κ).colsStack ι) (fun _ => X.colsStack κ) (fun _ => rfl) U
  exact (congrArg (X.colsJoin ι κ).map e).symm.trans h

end Ob
end OAI.NumberTheory.BSD.RADCOM.Sheet
