/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.FrameSet
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Family.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Ren.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.ProdDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.CohDefs

/-! # Basis stages of pens and vectors -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C12
open scoped Quaternion

/-- A basis stage: quaternionic vectors indexed by `I` together with pens for each vector and
setting. -/
structure BasisStage (T : Tower) (D : Coh) (a : ℕ) (I : Type) (Z : Type*) where
  /-- The quaternionic vector for each index in `I`. -/
  v : I → QCol (Fin a)
  /-- The pen for each index and setting. -/
  F : I → Setting Z → Pen T D.C

variable {T : Tower} {D : Coh} {a : ℕ} {I : Type} {Z : Type*}
variable (c : BasisStage T D a I Z)

namespace BasisStage

/-- The reading of the basis vector `i` in setting `ρ`: `v i` scaled by the quaternion of the
setting. -/
def read (s : Z → ℍ) (i : I) (ρ : Setting Z) : QCol (Fin a) :=
  c.v i * QMat.scalar (ρ.val s)

/-- The product of the pen for `i` with the pen for `j` moved to slot 3. -/
def pair (i j : I) (ρ τ : Setting Z) : Pen T D.C :=
  (c.F i ρ).prod ((c.F j τ).ren {3} (Equiv.swap 1 3))

/-- A good stage: the vectors form a real basis and the pens are neutral rank-one families with the
expected degrees. -/
structure Good [D.C.Linear KB] [Fintype I] (s : Z → ℍ) : Prop where
  basis : Function.Bijective fun x : I → ℝ => ∑ i, x i • c.v i
  family (i ρ) : (c.F i ρ).Family
  supp (i ρ) : (c.F i ρ).supp = {1}
  neutral (i ρ) : D.Neutral ((c.F i ρ).obj 0)
  rk (i ρ) : (c.F i ρ).rk = 1
  unary (i ρ) : D.d ((c.F i ρ).obj (.diagId {1})) = ‖c.read s i ρ‖ ^ 2
  sum (i j ρ τ) :
    D.d ((c.pair i j ρ τ).obj (QMat.unitRow 1 + QMat.unitRow 3).sq) =
      ‖c.read s i ρ + c.read s j τ‖ ^ 2

end BasisStage
end OAI.NumberTheory.BSD.RADCOM.C12
