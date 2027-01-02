/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Casting.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Loc.Defs

/-!
# Specialization intersections from form witnesses
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G Sheet

/-- Charges of intersections of specialized cuts satisfy the stated relation at every place with
matching shift and weight. -/
class SpecTheory : Prop where
  inter {P : Type} {ν : P → ℝ} {W : Coh} [W.Strict] {S : Stage ν}
    {shift : P → ℝ → W.C.Ob → W.C.Ob} {A : S.F} {B}
    (d : Item S shift A B)
    (p : P) (v : W.Place) (hs : shift p = v.shift) (hw : v.weight = ν p)
    {t : ℝ} (ht : 0 ≤ t)
    {x y : S.X A} (hx : IsInd x) (hy : IsInd y)
    (fx : S.h x ≠ ⊤) (fy : S.h y ≠ ⊤) :
    W.charge (v.spec t B (d.cut x) ⊓ v.spec t B (d.cut y)) =
      ν p * W.r B * charge (S.R p) x (S.R p (dil t y))
  eq {P : Type} {ν : P → ℝ} {W : Coh} [W.Strict] {S : Stage ν}
    {shift : P → ℝ → W.C.Ob → W.C.Ob} {A : S.F} {B}
    (d : Item S shift A B)
    (p : P) (v : W.Place) (hs : shift p = v.shift) (hw : v.weight = ν p)
    {t : ℝ} (ht : 0 ≤ t)
    {x y : S.X A} (hx : IsInd x) (hy : IsInd y)
    (fx : S.h x ≠ ⊤) (fy : S.h y ≠ ⊤)
    (e : S.R p (dil t x) = S.R p (dil t y)) :
    v.spec t B (d.cut x) = v.spec t B (d.cut y)

alias Item.spec_inter := SpecTheory.inter
alias Item.spec_eq := SpecTheory.eq

end OAI.NumberTheory.BSD.RADCOM.C03.Casting
