/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Kite
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.DepthDefs

/-!
# Three-point estimate interface

For a family of kites over boxes with subdivision and prefix
compatibility, all moving packet rectangles are light.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
open Sheet Set

variable {W : Coh} [W.Zonal] {E : Curve}

/-- A family of kites over boxes, each satisfying the kite laws and compatible under resizing and
subdivision of boxes. -/
structure Series (K : Box → Kite W E) (Ps : GoodSet) (a : ℝ) : Prop where
  laws (B) : (K B).Laws Ps B a
  resize (B) : ∀ u ∈ Icc 0 B.h,
    let A := B.band.box u
    ∃ f : W.C.Arr, (f :ₒ (K B).amb ⟶ (K A).amb) ∧
      ∀ P ∈ E.labels, ∀ y,
        (K B).age u ⊔ (K B).pkt P y = (W.η.arr f).comap ((K A).pkt P y)
  split (B : Box) {ι : Type} [Fintype ι] {A : ι → Box} :
    B.Split A →
      (∑ i, (K (A i)).rank) = (K B).rank ∧
      ∃ f : ι → W.C.Arr, (∀ i, f i :ₒ (K B).amb ⟶ (K (A i)).amb) ∧
        (∀ X, X ≤ (K B).gen.full → (∀ i, X ≤ (W.η.arr (f i)).ker) → X = ⊥) ∧
        ∀ i, ∀ P ∈ E.labels, ∀ y,
          (W.η.arr (f i)).map ((K B).pkt P y) ≤ (K (A i)).pkt P y

/-- Three-point estimate: every kite in a `Series` is light on its box. -/
class ThreePoint : Prop where
  light {W : Coh} [W.Zonal] {E K Ps a} : Series (W := W) (E := E) K Ps a →
    ∀ B, (K B).Light B a

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
