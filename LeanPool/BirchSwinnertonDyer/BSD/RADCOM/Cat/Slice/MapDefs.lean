/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Slice.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Maps.Defs

/-! Map slices by a sheet functor. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map
variable {C D : Sheet} (F : C.Map D)

/-- The image of a slice under a sheet functor, applied to its objects and arrows. -/
def slice (s : C.Slice) : D.Slice :=
  ⟨F.ob s.host, F.ob s.mid, F.ob s.obj, F.arr s.i, F.arr s.p⟩

/-- The host, middle and object of a slice all lie in the domain of `F`. -/
structure SliceDom (s : C.Slice) : Prop where
  host : F.Dom s.host
  mid : F.Dom s.mid
  obj : F.Dom s.obj

@[simp] theorem host_slice (s : C.Slice) :
    (F.slice s).host = F.ob s.host := rfl

@[simp] theorem mid_slice (s : C.Slice) :
    (F.slice s).mid = F.ob s.mid := rfl

@[simp] theorem obj_slice (s : C.Slice) :
    (F.slice s).obj = F.ob s.obj := rfl

@[simp] theorem i_slice (s : C.Slice) :
    (F.slice s).i = F.arr s.i := rfl

@[simp] theorem p_slice (s : C.Slice) :
    (F.slice s).p = F.arr s.p := rfl

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
