/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofDeck.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Cover
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.H.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Inj
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofDeck
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Cover.Consequences

/-! # Consequences of `UnaryCoh` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open CategoryTheory AG AG.Space Function

theorem AG.Line.injective_Hpull_zsmul_pi
    {ι : Type} [Finite ι] (E : ι → Curve) {F : Type} [Field F] [IsAlgClosed F]
    [∀ i, (E i).Smooth F] {n : ℤ} (hn : (n : F) ≠ 0)
    (L : Line (pi fun i => (E i).X F)) (q : ℕ) :
    Injective (L.Hpull (n • 𝟙 _) q) :=
  UnaryCoh.injective E hn L.bundle q

end OAI.NumberTheory.BSD.RADCOM
