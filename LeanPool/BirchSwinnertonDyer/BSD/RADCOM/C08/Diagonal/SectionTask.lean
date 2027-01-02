/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Section.GammaDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.PriceDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pressure.CapDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Core

/-! # Section diagonal interface -/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR Filter

variable {W : Coh} {G : QGroup}

/-- Laws expressing diagonal cuts as sections of one kernel against another, with symmetric
capacities. -/
structure Rotor.SectionDiag (R : Rotor W G) : Prop where
  Γ_ker {T S : Kernel W G} (hT : T.Input R) (hS : S.Input R)
      {P : Profile G} (hP : P.Lsc) :
    T.Γ R S.obj (S.ker P) = T.diag S P
  cap_masked {T S : Kernel W G} (hT : T.Input R) (hS : S.Input R)
      {A X} (hX : R.action.Core A X) {P : Profile G} (hP : P.Lsc) :
    S.ρ * W.cap (T.obj * A) (T.masked R A X P) S.width =
      T.ρ * W.cap (S.obj * A) (S.ker P.rev * X) T.width
  lower {A X} (hX : R.action.Code A X)
      {P : Profile G} (hP : R.price.Regular P)
      {β : ℝ} (hβ : ∀ ε : ℝ, 0 < ε → ∀ᶠ w in atTop,
        ↑(w * P.comass + β - ε : ℝ) ≤ R.price.cost w P)
      {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℝ, ∀ ⦃T : Kernel W G⦄, T.Input R → w ≤ T.width →
      T.ρ * ((T.width * P.comass + β) * len X + P.comass * W.deg A X - ε) ≤
        -W.deg (T.obj * A) (T.masked R A X P)

namespace C08

/-- Theorem interface: every lawful rotor with tapes satisfies the section diagonal laws. -/
class SectionDiagTheory : Prop where
  section_diag {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    (R : Rotor W G) [R.Law] [R.HasTapes] : R.SectionDiag

end C08

end OAI.NumberTheory.BSD.RADCOM
