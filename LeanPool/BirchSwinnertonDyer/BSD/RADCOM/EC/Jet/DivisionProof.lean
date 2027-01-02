/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.Division
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.AG.Grid
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.AG.Divide
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Ample
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Cartier

/-! # Proof of division by point sections -/

namespace OAI.NumberTheory.BSD.RADCOM
open CategoryTheory AG

private theorem cartier {E : Curve} {A : Type} [CommRing A] [IsLocalRing A] [E.Smooth A]
    (P : E.Proj A) : (E.X A).Cartier (E.zAt P) :=
  (E.cartier_sz A).iso (asIso (E.minusProj P))

public instance jetDivision : JetDivision where
  monic {E A} _ _ _ P :=
    ⟨⟨_, E.zAt_mem P⟩, (cartier P).cancel_line⟩
  divide {E A} _ _ _ P {L s} hs hz := by
    have hz' {R} (x : E.X A R) (hx : E.zAt P x = 0) : s x = 0 := by
      have : x = (E.X A).mapOne (R := LR.self A) (Algebra.ofId A R) P :=
        (E.zAt_eq_zero _ _).mp hx
      rw [this, L.map_sect_one hs, hz, map_zero, mul_zero]
    obtain ⟨t,ht,e⟩ := (cartier P).divide_line (E.zAt_mem P) hs hz'
    exact ⟨t,ht,e.symm⟩

end OAI.NumberTheory.BSD.RADCOM
