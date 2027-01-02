/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Slice.MapDefs

/-! Saturated slices. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable (W : Coh)

/-- Saturated interval on a bundle. -/
structure Sat (s : W.C.Slice) : Prop where
  valid : s.Valid
  host : W.Bundle s.host
  obj : W.Bundle s.obj
  hi : W.Saturated s.host s.hi

/-- Saturated slice on two regular cuts in A. -/
def slice (A : W.C.Ob) (lo hi : W.G.Cut) : W.C.Slice :=
  A.slice (W.sat A lo) (W.sat A hi)

/-- Interval object. -/
def cell (A : W.C.Ob) (lo hi : W.G.Cut) : W.C.Ob := (W.slice A lo hi).obj

/-- The subobject slice of `A` at the saturated cut of `x`. -/
def preSlice (A : W.C.Ob) (x : W.G.Cut) : W.C.Slice :=
  A.subSlice (W.sat A x)

/-- The quotient slice of `A` at the saturated cut of `x`. -/
def postSlice (A : W.C.Ob) (x : W.G.Cut) : W.C.Slice :=
  A.quotSlice (W.sat A x)

variable (A : W.C.Ob)

@[simp] theorem host_slice (x y : W.G.Cut) :
    (W.slice A x y).host = A := rfl

@[simp] theorem mid_slice (x y : W.G.Cut) :
    (W.slice A x y).mid = W.pre A y := rfl

@[simp] theorem obj_slice (x y : W.G.Cut) :
    (W.slice A x y).obj = W.cell A x y := rfl

@[simp] theorem i_slice (x y : W.G.Cut) :
    (W.slice A x y).i = W.inc A y := rfl

@[simp] theorem host_preSlice (x : W.G.Cut) :
    (W.preSlice A x).host = A := rfl

@[simp] theorem mid_preSlice (x : W.G.Cut) :
    (W.preSlice A x).mid = W.pre A x := rfl

@[simp] theorem obj_preSlice (x : W.G.Cut) :
    (W.preSlice A x).obj = W.pre A x := rfl

@[simp] theorem i_preSlice (x : W.G.Cut) :
    (W.preSlice A x).i = W.inc A x := rfl

@[simp] theorem p_preSlice (x : W.G.Cut) :
    (W.preSlice A x).p = (W.pre A x).id := rfl

@[simp] theorem host_postSlice (x : W.G.Cut) :
    (W.postSlice A x).host = A := rfl

@[simp] theorem mid_postSlice (x : W.G.Cut) :
    (W.postSlice A x).mid = A := rfl

@[simp] theorem obj_postSlice (x : W.G.Cut) :
    (W.postSlice A x).obj = W.post A x := rfl

@[simp] theorem i_postSlice (x : W.G.Cut) :
    (W.postSlice A x).i = A.id := rfl

@[simp] theorem p_postSlice (x : W.G.Cut) :
    (W.postSlice A x).p = W.proj A x := rfl

end OAI.NumberTheory.BSD.RADCOM.Coh
