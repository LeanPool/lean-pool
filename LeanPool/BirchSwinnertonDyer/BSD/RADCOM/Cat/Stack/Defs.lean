/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Finite biproducts in Sheets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}

open scoped Classical in
/-- Sum of arrows in a prescribed hom group. An entry with wrong type is treated as zero. -/
def Ob.sum (X Y : C.Ob) (s : Finset ι) (f : ι → C.Arr) : C.Arr where
  src := X
  tgt := Y
  run := ∑ i ∈ s, (Y.id ⊚ f i ⊚ X.id).run
  good := AddSubgroup.sum_mem _ fun i _ => (Y.id ⊚ f i ⊚ X.id).good

open scoped Classical in
/-- `Ob.sum` over a whole finite type. -/
def Ob.sumAll [Finite ι] (X Y : C.Ob) (f : ι → C.Arr) : C.Arr :=
  let := Fintype.ofFinite ι
  X.sum Y .univ f

open scoped Classical in
/-- A direct sum decomposition (finite biproduct fan). -/
@[ext]
structure Stack (C : Sheet) (ι : Type*) [Finite ι] where
  /-- The summand object at each index. -/
  part : ι → C.Ob
  /-- The total object of the direct sum. -/
  total : C.Ob
  /-- The injection arrow of each summand into the total object. -/
  inc : ι → C.Arr
  /-- The projection arrow from the total object to each summand. -/
  pr : ι → C.Arr
  inc_on (i) : inc i :ₒ part i ⟶ total
  pr_on (i) : pr i :ₒ total ⟶ part i
  pr_inc (i) : pr i ⊚ inc i = (part i).id
  pr_inc_ne {i j} : i ≠ j → pr i ⊚ inc j = (part j).zero (part i)
  sum_inc_pr : total.sumAll total (fun i => inc i ⊚ pr i) = total.id

namespace Stack

variable [Finite ι] [Finite κ]

open scoped Classical in
/-- Vertical stacking. -/
def lift (s : C.Stack ι) (X : C.Ob) (f : ι → C.Arr) : C.Arr :=
  X.sumAll s.total (fun i => s.inc i ⊚ f i)

open scoped Classical in
/-- Horizontal stacking. -/
def desc (s : C.Stack ι) (Y : C.Ob) (f : ι → C.Arr) : C.Arr :=
  s.total.sumAll Y (fun i => f i ⊚ s.pr i)

open scoped Classical in
/-- Block diagonal arrow with specified source and target decompositions. -/
def diag (s t : C.Stack ι) (f : ι → C.Arr) : C.Arr :=
  s.total.sumAll t.total (fun i => t.inc i ⊚ f i ⊚ s.pr i)

open scoped Classical in
/-- Matrix arrow from `s` to `t`, inputs row then column. -/
def mat (s : C.Stack ι) (t : C.Stack κ) (f : κ → ι → C.Arr) : C.Arr :=
  t.lift s.total fun j => s.desc (t.part j) (f j)

open scoped Classical in
/-- Direct sum of cuts on the summands. -/
def box (s : C.Stack ι) (U : ι → C.Cut) : C.Cut :=
  let := Fintype.ofFinite ι
  Finset.univ.sup fun i => (s.inc i).map (U i)

open scoped Classical in
/-- Pack a tuple. -/
def pack (s : C.Stack ι) (x : ι → C.El) : C.El :=
  let := Fintype.ofFinite ι
  ∑ i, s.inc i (x i)

end Stack

end OAI.NumberTheory.BSD.RADCOM.Sheet
