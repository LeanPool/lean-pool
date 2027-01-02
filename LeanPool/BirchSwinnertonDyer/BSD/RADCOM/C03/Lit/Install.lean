/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.Upgrade
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.ZoneInstall
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.Linear

/-! # Add coordinates over existing places -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

lemma Lit.install {W : Coh} [W.Here] (L : W.Lit ⊤)
    (H : ∀ r (t : ℝ), L.line (t • Bill.atRP r) = (W.place r).line t) :
    ∃ d : W.AddCoords, let := d.coords; W.lit = L := by
  obtain ⟨lin,hlin⟩ := L.exists_linear
  let C := L.tapeCuts H
  let := C.kit.zonal
  have h : @Lit.Agrees W C.kit.zonal lin L :=
    ⟨H,fun S _ p => C.kit_tape_im p S,hlin⟩
  exact ⟨⟨_,lin,L,h⟩,rfl⟩

end OAI.NumberTheory.BSD.RADCOM.Coh
