/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.CapAt
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.Tape
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Core

/-! # Rectangle estimate interface -/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open scoped Profile

namespace Rotor
variable {W : Coh} {G : QGroup}

/-- Specification of rectangle estimates for diagonal cuts of two input kernels. -/
structure RectangleSpec (R : Rotor W G) : Prop where
  clear_diag {T S : Kernel W G} (hT : T.Input R) (hS : S.Input R) (P : Profile G) :
    W.Clear (T.obj*S.obj) (T.diag S P)
  increment {T S : Kernel W G} (hT : T.Input R) (hS : S.Input R)
      {P F H : Profile G} (h : P.Rect F H) (M N : Profile G) :
    T.diag S P ⊓ (T.ker M * S.ker N) ≤ T.rect S (M+F) (N+H)
  /-- Reverse cutter rule: intersecting the thin rectangle with the
  diagonal at a smaller profile is free at the indicated width. -/
  cutter {P Q : Profile G} (hP : P.Lsc) (hQ : Q.Lsc) (h : Q ≪ₚ P) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {T S : Kernel W G}, T.Normal R → S.Input R →
      ∀ {E : Profile G}, E.Lsc → E.ThinAt 1 δ → ∀ z : Z G,
        let U := T.rect S (E.rt z) (P.rt z)
        W.capAt z.R (T.obj*S.obj) (U ⊓ T.diag S Q) E.comass =
          W.capAt z.R (T.obj*S.obj) U E.comass

end Rotor

namespace C08

/-- Theorem interface: every lawful rotor with tapes satisfies the rectangle specification. -/
class RectangleTheory : Prop where
  spec {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    (R : Rotor W G) [R.Law] [R.HasTapes] : R.RectangleSpec

end C08

variable {W : Coh} [W.Core] [W.Scaled] {G : QGroup}

end OAI.NumberTheory.BSD.RADCOM
