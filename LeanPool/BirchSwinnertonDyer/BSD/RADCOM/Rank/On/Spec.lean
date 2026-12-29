/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Rank.On.MonoScale
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.Here
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Loc.Spec.Basic

/-!
# Specialization as monotone scaling
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} {v : W.Place} {A : W.C.Ob} {d : ℝ}

theorem Place.Extended.monoScaleOn [W.Strict] (e : v.Extended) (hd : 0 ≤ d) (a : W.Bundle A) :
    MonoScaleOn ⊥ (W.η.ob A).full len ⊥ (v.red d A).full W.charge (v.spec d A) (v.weight * d) where
  lo := v.spec_bot hd a
  hi := v.spec_full hd a
  mono _ hx _ hy := (e.dom ⟨a,hx.2⟩).mono hd (e.dom ⟨a,hy.2⟩)
  nonneg := mul_nonneg v.pos.le hd
  scale hx := by
    rw [e.charge_spec hd ⟨a,hx.2⟩, W.charge.zero, Cut.len_bot, sub_zero, sub_zero]

theorem monoScaleOn_spec [W.Here] (r : RP) (hd : 0 ≤ d) (a : W.Bundle A) :
    MonoScaleOn ⊥ (W.η.ob A).full len ⊥ ((W.place r).red d A).full W.charge
      ((W.place r).spec d A) d := by
  simpa only [W.place_weight, one_mul] using (W.extended r).monoScaleOn hd a

end OAI.NumberTheory.BSD.RADCOM.Coh
