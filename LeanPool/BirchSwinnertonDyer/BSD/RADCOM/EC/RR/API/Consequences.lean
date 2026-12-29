/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Width.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.H.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Complex
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.RR.API
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.RR.Provider

/-! # Consequences of `RR` -/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.Curve
open AG Module

namespace HasWidth

variable {E : Curve} {ι : Type} [Finite ι] {c : ι → Color} {W : HMat ι}

section

variable {A : Type} [CommRing A] [E.Smooth A] {I : OptI A} {L : Line (E.powX A c)}
variable (h : E.HasWidth I c L W)
include h

lemma concentrated_case {q} (hc : RRCase W q) : L.Concentrated q := (RR.rings h hc).1

lemma good_case {q} (hc : RRCase W q) : L.GoodBaseChange := (RR.rings h hc).2

lemma acyclic (hp : W.PosDef) : L.Acyclic := h.concentrated_case (.pos hp)

lemma goodBaseChange (hp : W.PosDef) : L.GoodBaseChange := h.good_case (.pos hp)

end

variable {F : Type} [Field F] [E.Smooth F] {I : OptI F} {L : Line (E.powX F c)}
variable (h : E.HasWidth I c L W)
include h

lemma finrank_case {q} (hc : RRCase W q) :
    (finrank F (L.H q) : ℝ) = W.det := (RR.fields h hc).1

lemma finrank_sects (hp : W.PosDef) :
    (finrank F L.sects : ℝ) = W.det := by
  obtain ⟨a,b⟩ := RR.fields h (.pos hp)
  rwa [b]

lemma finite_sects_field (hp : W.PosDef) : Module.Finite F L.sects := by
  have hp' : 0 < (finrank F L.sects : ℝ) :=
    (h.finrank_sects hp).symm ▸ hp.det_pos
  exact Module.finite_of_finrank_pos (Nat.cast_pos.mp hp')

end HasWidth
end OAI.NumberTheory.BSD.RADCOM.Curve
