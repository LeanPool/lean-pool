/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Core
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Proof.Represent
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Proof.Total
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Proof.Cover
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.ProdDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Steps

/-! # Laws of the extended pencil -/

namespace OAI.NumberTheory.BSD.RADCOM.Pen

public instance laws : Laws where
  toSteps := inferInstance
  cover := Proof.cover
  extension hf := by
    obtain ⟨G,hs,hd,e,hg⟩ := Proof.extension_lex hf
    exact ⟨G,hs,hd,e,hg,fun h => Proof.extension_ex h hs hd e hg⟩
  hom := Proof.hom

end OAI.NumberTheory.BSD.RADCOM.Pen
