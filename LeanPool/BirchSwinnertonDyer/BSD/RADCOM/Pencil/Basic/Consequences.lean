/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Domain
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Koszul
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.Basic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Basic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Proof.Laws
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Domain.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Core.Consequences

/-! # Consequences of `Laws` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

namespace Pen

open Sheet

variable {T : Tower} {C : Sheet} {F G K : Pen T C}
  {D E : Set (HMat ℕ)} {u d : HMat ℕ} {s t : T.A}

variable [T.Laws] [C.Reg]

theorem RawLex.fill_lex (h : F.RawLex) : F.fill.Lex := h.fills.toLex

theorem RawLex.fill_eqOn (h : F.RawLex) : F.fill.EqOn F F.dom := h.fills.toEqOn

theorem RawLex.up_lex (h : F.RawLex) : F.up.Lex :=
  h.fill_lex.over h.toGrid.hull.subset_all h.toGrid.hull

theorem RawEx.up_ex (h : F.RawEx) : F.up.Ex := h.rawLex.fills.ex h

theorem RawLex.up_eqOn (h : F.RawLex) : F.up.EqOn F F.dom :=
  (F.fill.eqOn_over _).trans h.fill_eqOn

theorem RawLex.lex (h : F.RawLex) (hd : Domain F.supp F.dom) : F.Lex :=
  h.up_eqOn.symm.lex h.up_lex (Finset.Subset.refl _) h.subset_up hd

theorem RawEx.ex (h : F.RawEx) (hd : Domain F.supp F.dom) : F.Ex :=
  h.rawLex.up_eqOn.symm.ex h.up_ex (Finset.Subset.refl _) h.subset_up hd

theorem RawLex.lexAt (h : F.RawLex) (hu : u ∈ F.dom) (hv : u + d ∈ F.dom)
    (hw : u + d + d ∈ F.dom) (hon : d.On F.supp) (hs : d.Step)
    (hp : T.Pencil d s t) : F.LexAt u d s t :=
  (h.up_eqOn.lexAt hu hv hw hp).mp (h.up_lex.lexAt (h.subset_up hu) hon hs hp)

theorem RawEx.exAt (h : F.RawEx) (hu : u ∈ F.dom) (hv : u + d ∈ F.dom)
    (hw : u + d + d ∈ F.dom) (hon : d.On F.supp) (hs : d.Step)
    (hp : T.Pencil d s t) : F.ExAt u d s t :=
  (h.rawLex.up_eqOn.exAt hu hv hw hp).mp (h.up_ex.exAt (h.subset_up hu) hon hs hp)

end Pen
end OAI.NumberTheory.BSD.RADCOM
