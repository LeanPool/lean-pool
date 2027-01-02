/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Recovery.Hamper
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.Full

/-! # The recovery theorem -/

namespace OAI.NumberTheory.BSD.RADCOM.C04.Recovery

/-- A hamper carrying a family yields a packet restriction system with the same walls that is full
after diagonal shifts. -/
public class Theorem : Prop where
  recover {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]
    {E : Curve} {H : Hamper W P E} {C : ℝ} :
    H.Family C →
    ∃ q : PacketRF W P E, q.toWallRep = H.toWallRep ∧
      ∃ K, 0 ≤ K ∧ ∀ s, (q.shift (-HMat.diagId s)).Full s 1 K

end OAI.NumberTheory.BSD.RADCOM.C04.Recovery
