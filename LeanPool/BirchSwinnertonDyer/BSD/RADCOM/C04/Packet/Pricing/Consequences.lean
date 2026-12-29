/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.Full
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.Pricing
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.PricingProof

/-! # Consequences of `Pricing` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PacketRF

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
  {q : PacketRF W P E} {s : Finset ℕ} {c K : ℝ} {A : HMat ℕ} {v : QRow ℕ}

theorem Full.gridBound (h : q.Full s c K) {r : GridTest E} (hr : r.Valid s) :
    q.gridPrice s r ≤ (q.gS r.A r.B r.B.mass).rk * PacketGrid.bound r.B K (r.a s) r.I r.n :=
  ((h.toBasic.priceBound_iff).mp h.priceBound).1 hr

theorem Full.diagBound (h : q.Full s c K)
    (hA : (WallDom.rat s).Valid A) (pd : A.PosDefOn s) (hv : PacketRow s v)
    {t} (ht : 0 < t) (rt : RatReal t) (B : Box) (w : ℝ) :
    (q.rf A).PacketDB (A.span s v) (q.packet A v) B w t :=
  ((h.toBasic.priceBound_iff).mp h.priceBound).2 hA pd hv ht rt B w

end OAI.NumberTheory.BSD.RADCOM.PacketRF
