/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.CapAt
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.Tape
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Core
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.RectTask
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.Rectangle

/-! # Consequences of `RectangleTheory` -/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open scoped Profile

variable {W : Coh} [W.Core] [W.Scaled] {G : QGroup}

theorem Rotor.rectangle_spec (R : Rotor W G) [R.Law] [R.HasTapes] :
    R.RectangleSpec :=
  C08.RectangleTheory.spec R

namespace Kernel.Input

variable {R : Rotor W G} [R.Law] [R.HasTapes] {T S : Kernel W G}

theorem clear_diag (hT : T.Input R) (hS : S.Input R) (P : Profile G) :
    W.Clear (T.obj*S.obj) (T.diag S P) :=
  R.rectangle_spec.clear_diag hT hS P

theorem increment (hT : T.Input R) (hS : S.Input R)
    {P F H : Profile G} (h : P.Rect F H) (M N : Profile G) :
    T.diag S P ⊓ (T.ker M * S.ker N) ≤ T.rect S (M+F) (N+H) :=
  R.rectangle_spec.increment hT hS h M N

end Kernel.Input
end OAI.NumberTheory.BSD.RADCOM
