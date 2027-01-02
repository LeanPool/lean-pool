/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.Full
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.Neutral
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.Input
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.SepCat

/-! # Interface for the transfer service -/

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

/-- The transfer service: a lifting conclusion for packet systems satisfying separation, fullness
and triangle hypotheses. -/
public class Service : Prop where
  lift
    (T : Tower) [T.Laws] [T.CouplingInput]
    {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [W.Monster]
    {P : GoodSet} [W.RRegular P] {E : Curve} {K : ℝ} {D₀ : ℕ → ℕ}
    {q : PacketRF W P E} :
    (∀ p : Nat.Primes, p ∈ P → E.Good p) →
    Sep.CatSep D₀ W.N →
    (∀ s : Finset ℕ, let w := q.shift (-HMat.diagId s); w.Full s 1 K ∧ w.Triangle s) →
    ∀ (c : Color) (s : Finset ℕ), (∀ i ∈ s, color i = c) →
      ∃ (q' : PacketRF W P E) (m : MarkMap T (W.R P)),
        q'.Full s 1 K ∧ q'.Marked s m

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
