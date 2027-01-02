/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.FA.Incoming
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.FA.Stitch
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Recovery.Hamper
public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.Canonical

/-! # Assembly of cohomology theories -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA

open Lift

/-- Assembles local ambient theories for every triple into one theory with regular restrictions and
recovery hampers for all curves. -/
class Assembly : Prop where
  assemble {ι : Type} (E : ι → Curve)
    (T : ∀ i, Tariff (E i)) (valid : ∀ i, (T i).Valid)
    (P : GoodSet) (hp : ∀ i p, p ∈ P → (E i).PGood p)
    (D₀ : ℕ → ℕ)
    (h : ∀ t : Triple, ∃ W : Coh, ∃ _ : W.Coords, LitReady D₀ W ∧
      ∀ i, ∃ B : Bay, B.Incoming t (T i) ∧ B.Receives W) :
    ∃ W : Coh, ∃ _ : W.Coords, LitReady D₀ W ∧
      ∃ _ : W.RRegular P, ∀ i, ∃ H : Recovery.Hamper W P (E i), H.Family (T i).C

end OAI.NumberTheory.BSD.RADCOM.C04.FA
