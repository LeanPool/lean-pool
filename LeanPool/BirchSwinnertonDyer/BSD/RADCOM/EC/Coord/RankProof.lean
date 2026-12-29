/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Coord.WidthRank
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.RR.API
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.H.Higher
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.H.Zero
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Width.Has
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Width.Rename
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Const
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Cube
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.H.Proof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.RR.Provider
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.RR.API.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.H.Higher.Consequences

/-!
# Section dimensions by restricting support
-/

namespace OAI.NumberTheory.BSD.RADCOM.Curve

open AG

private noncomputable def sectsRestr (E : Curve)
    {F : Type} [Field F] [E.Smooth F] (I : OptI F)
    {ι : Type} (c : ι → Color) {W : HMat ι} {s : Finset ι} (h : W.On s) :
    (E.width I (c ∘ ((↑) : s → ι)) (W.restr s)).sects ≃ₗ[F]
      (E.width I c W).sects := by
  rw [← E.width_restr_of_on I c h]
  exact LinearEquiv.ofBijective _ (E.axes_Γpull_bijective c Subtype.val_injective _)

public instance widthRank : WidthRank where
  finite E {F} _ _ I {ι} c W := by
    obtain ⟨s,hs⟩ := W.exists_on
    refine (Module.Finite.equiv_iff (E.sectsRestr I c hs)).mp ?_
    have := RR.projective E F (c ∘ ((↑) : s → ι))
    exact Line.GoodBaseChange.finite_sects (Cohigher.field _)
  finrank E {_} _ _ I {_ c _ s} h hs hp := by
    rw [← (E.sectsRestr I c hs).finrank_eq]
    exact (E.hasWidth I (h.restr s)).finrank_sects hp.restr

end OAI.NumberTheory.BSD.RADCOM.Curve
