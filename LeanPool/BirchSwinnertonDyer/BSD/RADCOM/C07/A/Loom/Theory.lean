/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.Loom.Packet
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.Loom.Shape
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.Full
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Diag.Defs

/-! # The loom law interface -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Cones

/-- The property that the loom of a suitably full packet system satisfies the loom law for valid
signed pairings. -/
class LoomTheory : Prop where
  law {W : Coh} [W.Coords] [W.TorComplete] {Ps : GoodSet} [W.RRegular Ps]
    (E : Curve) (h : Color) {q : PacketRF W Ps (h.curve E)} {Y Z : Finset ℕ} {A C : HMat ℕ}
    {m : Pairing (h.curve E).dyadic} {c K : ℝ}
    (full : q.Full Y c K) (good : ∀ p ∈ Ps, E.Good p)
    (hZ : ∀ i ∈ Z, color i = h)
    (hA : A.DP Y) (hC : C.DP Z) (valid : m.Valid Y Z) (signed : m.Signed) :
    (q.loom E h A C).Law Ps (.diag Y Z A C) m

end OAI.NumberTheory.BSD.RADCOM.Cones
