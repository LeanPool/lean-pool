/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Width.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.RR.Double
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.DiagPart

/-! # Width facts and diagonalization input classes -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.RRAux

open CategoryTheory AG AG.Space

/-- Methods we need on a fixed power. -/
structure WidthFacts (E : Curve) {F : Type} [Field F] [E.Smooth F]
    (I : OptI F) {ι : Type} [Fintype ι] (c : ι → Color) : Prop where
  integral {L W} : E.HasWidth I c L W → W.Integral I.isSome c

  linear {L W} (h : E.HasWidth I c L W) {B : QMat ι ι}
    (hB : B.Integral I.isSome c c) :
    E.HasWidth I c (L.pull (E.lin I c c B)) (W.pull B)

  comp {B C : QMat ι ι} (hB : B.Integral I.isSome c c) (hC : C.Integral I.isSome c c)
    (n : ℕ) (he : B * C = n • 1) :
    E.lin I c c C ≫ E.lin I c c B = n • 𝟙 _

  width_wall (j : ι) (b : pt F ⟶ (coord E c j).X F) :
    E.HasWidth I c (wall E c j b) (QMat.unitRow j).sq

  insert {L W} (h : E.HasWidth I c L W)
    (j : ι) (b : pt F ⟶ (coord E c j).X F) :
    E.HasWidth I (tailColor c j) (L.pull (insertAxis E c j b))
      (W.select (Subtype.val : {i // i ≠ j} → ι))

  model {L W} (h : E.HasWidth I c L W) (hW : W.Diagonal) :
    ∃ d, (∀ j, (d j : ℝ) = 4 * W.diagonal j) ∧ DoubleModel L d

/-- Hypothesis class supplying `WidthFacts` over fields and stability of `HasWidth` under maps from
rings to fields. -/
class WidthInput : Prop where
  get (E : Curve) {F : Type} [Field F] [E.Smooth F]
    (I : OptI F) {ι : Type} [Fintype ι] (c : ι → Color) : WidthFacts E I c

  base {E : Curve} {A : Type} [CommRing A] [E.Smooth A]
    {I : OptI A} {ι : Type} {c : ι → Color} {L W} (h : E.HasWidth I c L W)
    {F : Type} [Field F] [E.Smooth F] (φ : A →+* F) :
    E.HasWidth (I.map φ) c (L.base φ) W

/-- Hypothesis class: integral Hermitian widths can be diagonalized by integral matrices with `B * C
= n • 1` and `n` prime to `p ≠ 2`. -/
class DiagInput : Prop where
  safe {ι : Type} [Finite ι] {c : ι → Color} {g : Prop} {W : HMat ι}
    (h : W.Integral g c) {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) :
    ∃ (B C : QMat ι ι) (n : ℕ), ¬ p ∣ n ∧ B.Integral g c c ∧ C.Integral g c c ∧
      B * C = n • 1 ∧ (W.pull B).Diagonal

end OAI.NumberTheory.BSD.RADCOM.RRAux
