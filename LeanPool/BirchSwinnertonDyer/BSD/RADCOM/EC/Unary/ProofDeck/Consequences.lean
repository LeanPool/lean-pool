/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Positive
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Shift
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Inj
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Detect
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Const
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofDeck
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Cube
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofCover
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofRR
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofShifts
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofStable
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Inj.Consequences

/-! # Consequences of `UnaryShifts` -/

public section

namespace OAI.NumberTheory.BSD.RADCOM
open CategoryTheory AG AG.Space UnaryAux

section

instance unaryCoh : UnaryCoh where
  injective {ι m} _ _ _ E {F} _ _ _ {n} hn V q := by
    let := Fintype.ofFinite ι
    exact (UnaryShifts.pi E hn).injective (detect_pi F E) hn (fibers_pi E F hn)
      (fun _ => theta_descends E F (fun i => detect_curve _ _) (detect_pi F E) hn) V q

private lemma descends_pi {ι : Type} [Finite ι] (E : ι → Curve)
    (F : Type) [Field F] [IsAlgClosed F] [∀ i, (E i).Smooth F]
    {n : ℤ} (hn : (n:F) ≠ 0) (L : Line (pi fun i => (E i).X F)) :
    Descends n L := by
  let := Fintype.ofFinite ι
  intro s
  exact BDescends.line ((UnaryShifts.pi E hn).descends (detect_pi F E) hn (fibers_pi E F hn)
    (fun _ => theta_descends E F (fun _ => detect_curve _ _) (detect_pi F E) hn) L.bundle)

instance unaryDeck : UnaryDeck where
  pi E F _ _ _ := deckFacts (detect_pi F E) (fibers_pi E F) (descends_pi E F)
  curve E F _ _ _ :=
    deckFacts (detect_curve E F) (fibers_curve E F) (fun hn =>
      Descends.of_retract (descends_pi (fun _ : Unit => E) F hn)
        (Hom.pi fun _ => 𝟙 _) (proj _ ()) rfl rfl rfl)

end
end OAI.NumberTheory.BSD.RADCOM
