/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Interp.Sec
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Fam.FiniteXY
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length

/-! # Readable XY coordinates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.XY

open CategoryTheory AG AG.Space C11EC

variable {C : Sheet} [C.Linear KB] {W : C.Ob} {I : Type} [Fintype I]
variable (P : GaugeOp W I) (a : I → Γ) (w : I → ℤ)

/-- The line with step theta removed. -/
def leg (a : I → Γ) (w : I → ℤ) (r : Γ) : Line (mp I) :=
  torLine a - theta.pull (row r w)

variable (S : Subalgebra KB W.End)

/-- Conditions for reading coordinates: finiteness of `XY` along each row and membership of
normalized coordinates in `S`. -/
structure Reading : Prop where
  finite (r : Γ) : FiniteXY (P.y ≫ row r w)
  coords : a = 0 → P.Normalized →
    P.act (xcoord (P.y ≫ row 0 w)) ∈ S ∧ P.act (ycoord (P.y ≫ row 0 w)) ∈ S
  step (r : Γ) :
    let b := pathT a w r
    ∃ f, (leg b w r - leg a w 0).Frame f ∧
      ∃ u : W.Endˣ, P.val (P.base a) (P.base b) f = (u : W.End) ∧
        let v := P.gauge b * u * (P.gauge a)⁻¹
        (v : W.End) ∈ S ∧ (↑(v⁻¹) : W.End) ∈ S

/-- Theorem interface for reading XY coordinates from a reflecting gauge operator with enough
spanning section matrices. -/
class ReadingService : Prop where
  read {C : Sheet} [C.Length] [C.Ranked] [C.Linear KB] {W : C.Ob}
    {I : Type} [Fintype I] (P : GaugeOp W I) (a : I → Γ) (w : I → ℤ)
    (S : Subalgebra KB W.End) (hp : P.Reflects)
    (d : ℤ) (hd : 4 ≤ d)
    (h :
      let m := P.secMat a w (d • theta) d
      ∀ D : Finset Γ, (D.card : ℤ) = d →
        ∃ n : Matrix (Fin d.toNat) D W.End,
          n * m.submatrix (fun i : D => i.val) id = 1 ∧ ∀ t j, (m * n) t j ∈ S) :
    Reading P a w S

end OAI.NumberTheory.BSD.RADCOM.C11.XY
