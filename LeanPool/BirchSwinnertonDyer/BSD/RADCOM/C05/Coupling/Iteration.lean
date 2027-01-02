/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Rectangle
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Diag
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.FreeUl
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.KB
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! # Diagonal objects and arrows for iterated limits -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05
open Sheet

/-- Rank ultrapower (extension) over ℕ. -/
abbrev UPow (U : Ultrafilter ℕ) (C : Sheet) [C.Length] : Sheet :=
  UP U (fun _ => C)

variable (C : Sheet) [C.Length] [C.Ab] [C.Tensor]
  [C.Rectangle] [C.ProductLength] [C.Linear KB]

/-- A flattening from an iterated to a single extension. -/
structure Flatten (U : Ultrafilter ℕ) (V : ℕ → Ultrafilter ℕ) where
  /-- The single ultrafilter on `ℕ` used by the flattened extension. -/
  W : Ultrafilter ℕ
  [free : FreeUl W]
  /-- The map from the iterated ultrapower extension to the single extension along `W`. -/
  F : (UP U (fun i => UPow (V i) C)).Map (UPow W C)
  [total : F.Total]
  [pp : F.PP]
  [lengthPreserving : F.LengthPreserving]
  [strictAdd : F.StrictAdd]
  [sym : F.Sym]
  [strictMul : F.StrictMul]
  [linear : F.Linear KB]
  injective : Function.Injective F.ob
  ob (X : C.Ob) :
    F.ob (UP.ob U (fun i => (UP.diag (V i) C).ob X)) = (UP.diag W C).ob X
  arr (f : C.Arr) :
    F.arr (UP.arr U (fun i => (UP.diag (V i) C).arr f)) = (UP.diag W C).arr f

namespace Flatten

attribute [instance] free total pp lengthPreserving strictAdd sym strictMul linear

variable {C} {U V : Ultrafilter ℕ}
variable (G : Flatten C U (fun _ => V))

theorem diag_ob (X : C.Ob) :
    G.F.ob ((UP.diag U (UPow V C)).ob ((UP.diag V C).ob X)) = (UP.diag G.W C).ob X :=
  G.ob X

theorem diag_arr (f : C.Arr) :
    G.F.arr ((UP.diag U (UPow V C)).arr ((UP.diag V C).arr f)) = (UP.diag G.W C).arr f :=
  G.arr f

end Flatten

/-- Existence of flattenings. -/
class Iteration : Prop where
  exists_flatten (C : Sheet) [C.Length] [C.Ranked] [C.Ab] [C.Tensor]
      [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
      (U : Ultrafilter ℕ) [FreeUl U] (V : ℕ → Ultrafilter ℕ) :
      Nonempty (Flatten C U V)

end OAI.NumberTheory.BSD.RADCOM.C05
