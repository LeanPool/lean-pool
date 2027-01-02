/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.Full
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NeutralLinear
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NeutralTensor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.SepCat
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.Bridge
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Tagged

/-! # Interface for the stage construction -/

namespace OAI.NumberTheory.BSD.RADCOM.C06

/-- The stage service: from a tower, a suitable category and the separation and packet inputs, a
construction of its conclusion. -/
public class Stage : Prop where
  build (T : Tower) [T.Laws] [T.Levels] [T.Bridge]
    (W : Coh) (P : GoodSet)
    [W.Coords] [W.Dense] [W.Trimmed] [W.Monster] [W.TorComplete] [W.Scaled]
    [W.RRegular P]
    (sep : ∃ D₀, Sep.CatSep D₀ W.N)
    (input : ∀ h : Color, (∀ p ∈ P, (h.curve T.E).Good p) ∧
      ∃ (K : ℝ) (q : PacketRF W P (h.curve T.E)), 0 ≤ K ∧
        ∀ a : Finset ℕ,
          (q.shift (-HMat.diagId a)).Full a 1 K ∧
          (q.shift (-HMat.diagId a)).toWallRep.Triangle a) :
    (∃ Y : Tests T W.N, Y.Good ∧ Y.Tagged) ∧
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ s : Finset ℕ, s.Nonempty → (∀ i ∈ s, color i = .E) →
        ∃ (q : PacketRF W P T.E) (m : MarkMap T (W.R P)),
          q.Full s 1 K ∧ q.Marked s m

end OAI.NumberTheory.BSD.RADCOM.C06
