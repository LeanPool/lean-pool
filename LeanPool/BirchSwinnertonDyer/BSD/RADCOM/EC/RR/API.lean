/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Width.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.H.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Complex

/-! # Riemann-Roch interface for width lines -/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.Curve
open AG Module

/-- Cases of concentration in degree q used here. -/
inductive RRCase {ι : Type} [Finite ι] (W : HMat ι) : ℕ → Prop
  | pos (hp : W.PosDef) : RRCase W 0
  | neg (hn : (-W).PosDef) : RRCase W (Nat.card ι)
  | surface (h2 : Nat.card ι = 2) (hn : W.complexDet < 0) : RRCase W 1

/-- Riemann–Roch for widths. -/
class RR : Prop where
  projective (E : Curve) (A : Type) [CommRing A] [E.Smooth A]
    {ι : Type} [Finite ι] (c : ι → Color) :
    (E.powX A c).Projective

  rings {E : Curve} {A : Type} [CommRing A] [E.Smooth A]
    {ι : Type} [Finite ι] {c : ι → Color} {I : OptI A}
    {L : Line (E.powX A c)} {W : HMat ι} (h : E.HasWidth I c L W)
    {q : ℕ} (hc : RRCase W q) :
    L.Concentrated q ∧ L.GoodBaseChange

  fields {E : Curve} {F : Type} [Field F] [E.Smooth F]
    {ι : Type} [Finite ι] {c : ι → Color} {I : OptI F}
    {L : Line (E.powX F c)} {W : HMat ι} (h : E.HasWidth I c L W)
    {q : ℕ} (hc : RRCase W q) :
    (finrank F (L.H q) : ℝ) = W.det ∧ finrank F L.sects = finrank F (L.H 0)

namespace HasWidth

variable {E : Curve} {ι : Type} [Finite ι] {c : ι → Color} {W : HMat ι}

section

variable {A : Type} [CommRing A] [E.Smooth A] {I : OptI A} {L : Line (E.powX A c)}
variable (h : E.HasWidth I c L W)
include h

end

variable {F : Type} [Field F] [E.Smooth F] {I : OptI F} {L : Line (E.powX F c)}
variable (h : E.HasWidth I c L W)
include h

end HasWidth
end OAI.NumberTheory.BSD.RADCOM.Curve
