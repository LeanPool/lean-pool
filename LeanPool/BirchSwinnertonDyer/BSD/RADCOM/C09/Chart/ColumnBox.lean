/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Chart.Column
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Tensor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Transport

/-!
# Column boxes

A presentation of Z as X*Y gives a box `columnBox`:
take columns on X,Y to product columns on Z.

Likewise an isomorphism f : X → Y gives `A.repart`, for A columns
on Y: the same columns viewed as copies of X. We use this e.g. to
express that the value of a chart is independent of relabeling.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

variable {G : Sheet} {X Y Z : G.Ob} {f : G.Arr}

namespace Sheet.Ob.Col

section
variable (A : Y.Col) (hf : f :ₒ X ⟶ Y) (hi : f.Iso)

/-- The columns of `A` viewed as copies of `X` through the isomorphism `f`. -/
@[implicit_reducible] def repart : X.Col where
  I := A.I
  stack := A.stack.repart (fun _ => X) (fun _ => f)
    (fun i => (A.part i).symm ▸ hf) (fun _ => hi)
  part _ := rfl

@[simp] lemma total_repart : (A.repart hf hi).total = A.total := rfl
@[simp] lemma inc_repart (i : A.I) : (A.repart hf hi).inc i = A.inc i ⊚ f := rfl
@[simp] lemma pr_repart (i : A.I) : (A.repart hf hi).pr i = f.inv ⊚ A.pr i := rfl

end

section
variable [G.Tensor] (A : X.Col) (B : Y.Col)

/-- The product column frame on `X * Y` built from `A` and `B`. -/
@[implicit_reducible] def tensor : (X * Y).Col where
  I := A.I × B.I
  stack := A.stack.tensor B.stack
  part i := by rw [Stack.tensor_part, A.part, B.part]

@[simp] lemma total_tensor : (A.tensor B).total = A.total * B.total := rfl
@[simp] lemma inc_tensor (i : A.I × B.I) :
    (A.tensor B).inc i = A.inc i.1 * B.inc i.2 := rfl
@[simp] lemma pr_tensor (i : A.I × B.I) :
    (A.tensor B).pr i = A.pr i.1 * B.pr i.2 := rfl

end
end Sheet.Ob.Col

variable [G.Tensor] (hf : f :ₒ Z ⟶ X * Y) (hi : f.Iso)

/-- The box sending column frames on `X` and `Y` to product column frames on `Z`. -/
def columnBox : X.columnShell.Box Y.columnShell Z.columnShell where
  box A B := (A.tensor B).repart hf hi
  ok _ _ := trivial
  eta_box _ _ := rfl

@[simp] lemma columnBox_box (A : X.Col) (B : Y.Col) :
    (columnBox hf hi).box A B = (A.tensor B).repart hf hi := rfl

end OAI.NumberTheory.BSD.RADCOM
