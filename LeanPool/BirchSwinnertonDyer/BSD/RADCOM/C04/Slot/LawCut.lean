/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.Relations
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Diagram.Basic

/-! # Laws at a cut -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table

variable {C : Sheet} {P : GoodSet}

lemma RadialLaws.sub [C.Reg] {X : C.Radial} (h : X.RadialLaws P)
    {U} (hu : X.IsCut U) : (X.sub U).RadialLaws P :=
  h.of_mono (h.valid.sub U) (hu.isHom_incl h.valid) fun _ => Ob.mono_incl ..

lemma RadialLaws.quot [C.Coker] {X : C.Radial} (h : X.RadialLaws P)
    {U} (hu : X.IsCut U) : (X.quot U).RadialLaws P :=
  h.of_epi (h.valid.quot U) (hu.isHom_proj h.valid) fun _ => Ob.epi_proj ..

lemma RFLaws.sub [C.Reg] {X : C.RF} (h : X.RFLaws P)
    {U} (hu : X.IsCut U) : (X.sub U).RFLaws P :=
  h.of_mono (h.valid.sub U) (hu.isHom_incl h.valid) fun _ => Ob.mono_incl ..

lemma RFLaws.quot [C.Coker] {X : C.RF} (h : X.RFLaws P)
    {U} (hu : X.IsCut U) : (X.quot U).RFLaws P :=
  h.of_epi (h.valid.quot U) (hu.isHom_proj h.valid) fun _ => Ob.epi_proj ..

end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
