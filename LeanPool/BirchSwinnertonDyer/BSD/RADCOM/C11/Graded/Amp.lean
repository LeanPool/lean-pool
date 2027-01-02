/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Graded.Bundle
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Slice.StackDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Cols
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Grid

/-!
# Direct sums of filtrations (definitions)

`bundle` sums any finite family of filtrations `f`, using stack `a` on bases
and `b` on graded objects. The new stack uses `Stack.transp`: the double indexing of
the new graded object can group by grades or by the original family.
Each slice is the canonical bundled slice, with object the canonical direct
sum of the original stack parts at that grade.

`amp` is the corresponding column amplification. `cols` uses canonical columns.

`⊞` uses pointwise binary direct sums.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Fil
variable {C : Sheet} {γ : Type} [Finite γ] {ι : Type*} [Finite ι]

section Bundle
variable (f : ι → C.Fil γ) (a b : C.Stack ι) (hb : ∀ i, b.part i = (f i).gr)

/-- The stack of the grade `k` parts across a finite family of filtrations. -/
def threads (k : γ) : C.Stack ι := Sheet.stack fun i => (f i).stack.part k

/-- The direct sum of a finite family of filtrations, using the given stacks on the base and graded
objects. -/
def bundle (hb : ∀ i, b.part i = (f i).gr) : C.Fil γ where
  base := a.total
  cell k := Slice.bundle (fun i => (f i).cell k) a (threads f k)
  stack := {
    b.transp (fun i => (f i).stack) (threads f) hb (fun _ _ => rfl) with
    total := b.total
    part := fun k => (threads f k).total
  }

@[simp, wt] theorem bundle_base : (bundle f a b hb).base = a.total := rfl
@[simp, wt] theorem bundle_stack_total :
    (bundle f a b hb).stack.total = b.total := rfl
@[simp] theorem bundle_gr : (bundle f a b hb).gr = b.total := rfl
@[simp, wt] theorem bundle_stack_part (k : γ) :
    (bundle f a b hb).stack.part k = (threads f k).total := rfl

theorem bundle_stack :
    (bundle f a b hb).stack =
    b.transp (fun i => (f i).stack) (threads f) hb (fun _ _ => rfl) := rfl

end Bundle

section Amp
variable (f : C.Fil γ) (a b : C.Stack ι) (hb : ∀ i, b.part i = f.gr)

/-- The direct sum of copies of one filtration. -/
def amp (hb : ∀ i, b.part i = f.gr) : C.Fil γ :=
  bundle (fun _ => f) a b hb

@[simp, wt] theorem amp_base : (f.amp a b hb).base = a.total := rfl
@[simp, wt] theorem amp_stack_total : (f.amp a b hb).stack.total = b.total := rfl
@[simp] theorem amp_gr : (f.amp a b hb).gr = b.total := rfl
@[simp, wt] theorem amp_stack_part (k : γ) :
    (f.amp a b hb).stack.part k = (f.stack.part k).cols ι := rfl

/-- The filtration amplified to column objects indexed by `ι`. -/
def cols (ι : Type*) [Finite ι] : C.Fil γ :=
  f.amp (f.base.colsStack ι) (f.gr.colsStack ι) (fun _ => rfl)

@[simp, wt] theorem cols_base : (f.cols ι).base = f.base.cols ι := rfl
@[simp, wt] theorem cols_stack_total : (f.cols ι).stack.total = f.gr.cols ι := rfl
@[simp] theorem cols_gr : (f.cols ι).gr = f.gr.cols ι := rfl
@[simp, wt] theorem cols_stack_part (k : γ) :
    (f.cols ι).stack.part k = (f.stack.part k).cols ι := rfl

end Amp

instance : HasPlus (C.Fil γ) where
  plus f g := ⟨f.base ⊞ g.base, fun k => f.cell k ⊞ g.cell k, f.stack.pointPlus g.stack⟩

variable (f g : C.Fil γ)

@[simp, wt] theorem plus_base : (f ⊞ g).base = f.base ⊞ g.base := rfl
@[simp, wt] theorem plus_stack_total : (f ⊞ g).stack.total = f.gr ⊞ g.gr := rfl
@[simp] theorem plus_gr : (f ⊞ g).gr = f.gr ⊞ g.gr := rfl
@[simp, wt] theorem plus_stack_part (k : γ) :
    (f ⊞ g).stack.part k = f.stack.part k ⊞ g.stack.part k := rfl

theorem plus_stack : (f ⊞ g).stack = f.stack.pointPlus g.stack := rfl
theorem plus_cell (k : γ) : (f ⊞ g).cell k = f.cell k ⊞ g.cell k := rfl

end OAI.NumberTheory.BSD.RADCOM.Sheet.Fil
