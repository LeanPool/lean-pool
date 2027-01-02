/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Actual.LeafService
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.Theory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.StarTask
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Foliage.Code
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Foliage.Grow
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.Provided
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.Star

/-! # Foliage service class -/

namespace OAI.NumberTheory.BSD.RADCOM.C10
open C09 Weaver

private theorem Hut.actual {W : Coh} [W.Core] [W.Scaled] {G : QGroup} {a : ℕ}
    (h : Hut W G a) : h.room.Actual where
  toQueryLaw := h.queryLaw
  toTrialLaw := h.trialLaw
  toRounded := h.rounded
  stable := h.stable
  diag _ _ _ _ _ _ _ := rfl

public instance Room.leafService : Room.LeafService where
  actual {W} _ _ {G} _ {a} R _ _ L _ S _ link :=
    let h : Hut W G a := { R, L, S, link, short := Cloth.shortening link }
    ⟨h.room, rfl, rfl, h.actual⟩

end OAI.NumberTheory.BSD.RADCOM.C10
