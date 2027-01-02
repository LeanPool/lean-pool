/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.Full
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.Neutral
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Book.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.SepCat

/-! # The simultaneous construction interface -/

namespace OAI.NumberTheory.BSD.RADCOM.C04

/-- For every nonempty finite set of curves there is one cohomology theory with good primes and
priced packet families for each curve. -/
public class Construction : Prop where
  simultaneous (s : Finset Curve) (ne : s.Nonempty) :
    ∃ (P : GoodSet) (W : Coh)
      (_ : W.Coords) (_ : W.Dense) (_ : W.Trimmed)
      (_ : W.TorComplete) (_ : W.Scaled) (_ : W.Monster)
      (_ : W.RRegular P),
      W.Bookable ∧ (∃ D₀, Sep.CatSep D₀ W.N) ∧
      ∀ E ∈ s, (∀ p ∈ P, E.Good p) ∧
        ∃ (K : ℝ) (q : PacketRF W P E), 0 ≤ K ∧
          ∀ a : Finset ℕ,
            (q.shift (-HMat.diagId a)).Full a 1 K ∧
            (q.shift (-HMat.diagId a)).toWallRep.Triangle a

end OAI.NumberTheory.BSD.RADCOM.C04
