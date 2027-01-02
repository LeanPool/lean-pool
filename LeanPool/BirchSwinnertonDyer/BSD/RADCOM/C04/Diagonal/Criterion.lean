/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Series
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.Full

/-!
# Diagonal criterion

We package vertical hypotheses at a single real width. The packet
cuts must be given at all point labels; the conclusion uses dyadic
labels.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal

open Sheet

variable {W : Coh} [W.Coords] {E : Curve}

/-- Packet data on boxes and slots. -/
abbrev ExtendedPacket (W : Coh) (E : Curve) :=
  Box → ℝ → E.Point KB → ℝ → W.G.Cut

/-- Kite data at a box. -/
def kites (F : W.C.RF) (σ : ExtendedPacket W E) (w : ℝ) (B : Box) :
    Kite W E where
  amb := F.S B w
  age h := (W.η.arr (F.res B (B.band.box h) w)).ker
  pkt := σ B w

/-- Diagonal criterion: a series of kites uniform on `B` yields the packet bound `F.PacketDB` for
every positive `c`. -/
class Criterion : Prop where
  diagonal {W : Coh} [W.Coords] {E : Curve} {F : W.C.RF} {σ : ExtendedPacket W E}
      {w a Ps} :
    Series (kites F σ w) Ps a → ∀ {B}, (kites F σ w B).Uniform B →
    ∀ {c}, 0 < c → F.PacketDB a (fun T u g => σ T u g.val) B w c

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
