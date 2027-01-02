/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.KernelDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Cyl.Defs

/-! # Diagonal cuts of kernel pairs -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

variable {W : Coh} {G : QGroup}

namespace Profile

/-- Rectangles for a profile, bundled for definition of the diagonal. -/
structure Box (P : Profile G) where
  /-- The left profile of the rectangle. -/
  left : Profile G
  /-- The right profile of the rectangle. -/
  right : Profile G
  rect : P.Rect left right

instance (P : Profile G) : Inhabited P.Box :=
  ⟨0, 0, fun _ _ hx => (lt_irrefl _ hx).elim⟩

end Profile

namespace Kernel
variable (T S : Kernel W G)

/-- Rectangle associated to two profiles. -/
def rect (F H : Profile G) : W.G.Cut :=
  W.cyl T.obj S.obj (T.ker F) (S.ker H)

/-- Diagonal for a profile: intersection of all rectangles. -/
def diag (P : Profile G) : W.G.Cut :=
  ⨅ b : P.Box, T.rect S b.left b.right

variable [W.Metric]

theorem diag_le_rect {P F H} (h : Profile.Rect P F H) :
    T.diag S P ≤ T.rect S F H :=
  ciInf_le (by bddDefault) (⟨F, H, h⟩ : P.Box)

theorem le_diag {P} {X : W.G.Cut}
    (h : ∀ ⦃F H⦄, Profile.Rect P F H → X ≤ T.rect S F H) :
    X ≤ T.diag S P :=
  le_ciInf fun b => h b.rect

theorem le_diag_iff {P X} :
    X ≤ T.diag S P ↔ ∀ ⦃F H⦄, P.Rect F H → X ≤ T.rect S F H :=
  ⟨fun h _ _ r => h.trans (T.diag_le_rect S r), fun h => T.le_diag S h⟩

theorem diag_antitone : Antitone (T.diag S) := by
  intro P Q h
  apply T.le_diag S
  intro F H r
  apply T.diag_le_rect S
  intro x y hx hy
  exact (r hx hy).trans (mul_le_mul_of_nonneg_left (h _) y.R_pos.le)

end Kernel
end OAI.NumberTheory.BSD.RADCOM
