/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.BasisStage
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Oven
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Spectrum
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NeutralTensor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NeutralLinear
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.LinearDefs

/-! # Launching basis stages on axes -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C12
open scoped Quaternion

variable {T : Tower} {D : Coh} {a : ℕ} {Z : Type 1}
variable [One Z]
variable (H : Oven T D PUnit) (V : Oven T D Z) (s : Z → ℍ)

/-- Phase values at unit norm span all quaternions additively. -/
structure Span : Prop where
  one : s 1 = 1
  sum (q : ℍ) : ∃ n, ∃ z : Fin n → Z, (∀ i, ‖s (z i)‖ = 1) ∧ ∑ i, s (z i) = q

/-- A good basis stage whose horizontal and vertical pens are kept by the ovens `H` and `V`. -/
structure Launch [D.C.Linear KB] {I : Type} [Fintype I] (c : BasisStage T D a I Z) :
    Prop where
  good : c.Good s
  hor (i q) : H.Kept (fun _ => c.F i (.hor q))
  vert (i q) : V.Kept (fun z => c.F i (.vert q z))

namespace Spectrum

/-- A kept rank-one vertical pen family at point `x` whose products with shown pens have the mixed
degrees of axis `j`. -/
structure Vertical [D.C.Linear KB] (S : Spectrum T D a) (V : Oven T D Z) (s : Z → ℍ)
    (j : Fin a) (x : ℕ) (K : Z → Pen T D.C) : Prop where
  kept : V.Kept K
  family (z) : (K z).Family
  supp (z) : (K z).supp = {x}
  rank : (K 1).rk = 1
  semi {u} : u ∈ (K 1).dom → D.Semi ((K 1).obj u) (u.diagonal x)
  mixed {F v y q} : S.Shows F v → F.supp = {y} → x ≠ y → v y = Pi.single j q →
    ∀ z, D.d (((K z).prod F).obj (QMat.unitRow x + QMat.unitRow y).sq) = ‖s z + q‖ ^ 2

/-- The oven `H` keeps every shown pen, and `V` has a vertical pen for each axis at points of colour
`E`. -/
structure Ground [D.C.Linear KB] (S : Spectrum T D a)
    (H : Oven T D PUnit) (V : Oven T D Z) (s : Z → ℍ) : Prop where
  hor {F v} : S.Shows F v → H.Kept (fun _ => F)
  vert (j) {x} : color x = .E → ∃ K, S.Vertical V s j x K

end Spectrum

/-- Theorem interface building the axis data from a launched basis stage and heated, stable ovens.
-/
class Synthesis : Prop where
  build
    {T : Tower} [T.Laws] {D : Coh} [D.Strict] [D.Metric] [D.TensorCompat] [D.Linear KB]
    {a : ℕ} (ha : 0 < a)
    {Z : Type 1} [One Z] {s : Z → ℍ} (hs : Span s)
    {Y : Tests T D.N} (hY : Y.Good)
    {H : Oven T D PUnit} [H.Laws] {V : Oven T D Z} [V.Laws]
    (hH : H.Heat (Y.push D.NIncl)) (hV : V.Heat (Y.push D.NIncl))
    (st : V.Stable s)
    {I : Type} [Fintype I] {c : BasisStage T D a I Z} (hc : Launch H V s c) :
    ∃ S : Spectrum T D a, S.Laws ∧ S.Calibrated (Y.push D.NIncl) ∧ S.Ground H V s

end OAI.NumberTheory.BSD.RADCOM.C12
