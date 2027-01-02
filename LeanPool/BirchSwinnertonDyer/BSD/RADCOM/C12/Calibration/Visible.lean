/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Calibration.Witness
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! Visibility for conditioned actions. -/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase
open Sheet Coh Diag
open scoped Quaternion

variable {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Strict] {F : W.Strong V} {L : Joint U V D}
  {G : QGroup} {Φ : CoreAction W G} {X : AG.Space KB}

/-- Horizontal and vertical witness conditions for actions. -/
structure Visible (R : Rig F L Φ) (A : Setting (ZSeq G ι) → D.LineAction X) : Prop where
  hor (q) : ∃ P : AG.Line X → Pack F L,
    (∀ l, (P l).tgt = (A (.hor q)).obj l) ∧
    ∀ (l m : AG.Line X) t, t ∈ (m-l).sects →
      (P l).Graph (P m) (D.η.arr ((A (.hor q)).map l m t))
  vert (q : ℍˣ) : ∃ c, ∃ P : Pack F L,
    (∀ l, R.Ready c P fun z => (A (.vert q z)).obj l) ∧
    ∀ (l m : AG.Line X) t, t ∈ (m-l).sects →
      ∃ g, P.Graph P g ∧ ∀ z, D.η.arr ((A (.vert q z)).map l m t) = g

end OAI.NumberTheory.BSD.RADCOM.C12.CalBase
