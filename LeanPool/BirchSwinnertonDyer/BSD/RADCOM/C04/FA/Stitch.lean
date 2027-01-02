/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.FA.Relay
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Lift.LitReady
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.FreeUl

/-! # Stitching a family of theories -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA

open Lift

/-- Second ambient realized in W. -/
def Bay.Receives (B : Bay) (W : Coh) [W.Zonal] : Prop :=
  ∃ R : Receiver W B.cost, R.InTune B.δ

/-- A family of literature-ready theories stitches into one whose relays receive every compatible
family of bays. -/
class Stitch : Prop where
  stitch {ι : Type} (U : Ultrafilter ι) [FreeUl U] (D₀ : ℕ → ℕ)
    (W : ι → Coh) [∀ i, (W i).Coords] (hw : ∀ i, LitReady D₀ (W i)) :
    ∃ V : Coh, ∃ _ : V.Coords, LitReady D₀ V ∧
      ∀ B : ι → Bay, (∀ i, (B i).Receives (W i)) → Nonempty (Relay U B V)

end OAI.NumberTheory.BSD.RADCOM.C04.FA
