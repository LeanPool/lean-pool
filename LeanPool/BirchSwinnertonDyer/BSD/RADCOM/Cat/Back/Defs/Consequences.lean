/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.ProductDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Back.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Back.Kit

/-! # Consequences of `BackAPI` -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet}

namespace BackKit

attribute [local instance] ab tens rect length

end BackKit

namespace Ob

@[simp] theorem back_zero : (0 : C.Ob).back = 0 :=
  (BackAPI.laws C).ob_zero

@[simp] theorem back_plus (X Y : C.Ob) : (X ⊞ Y).back = X.back ⊞ Y.back :=
  (BackAPI.laws C).ob_plus X Y

theorem perp_le (X : C.Ob) (U : C.Cut) : X.perp U ≤ X.back.full :=
  (BackAPI.laws C).perp_le X U

theorem orth_le (X : C.Ob) (V : C.Back.Cut) : X.orth V ≤ X.full :=
  (BackAPI.laws C).orth_le X V

theorem perp_anti (X : C.Ob) : Antitone X.perp :=
  (BackAPI.laws C).perp_anti X

theorem orth_anti (X : C.Ob) : Antitone X.orth :=
  (BackAPI.laws C).orth_anti X

theorem perp_orth_inf (X : C.Ob) (V : C.Back.Cut) :
    X.perp (X.orth V) = V ⊓ X.back.full :=
  (BackAPI.laws C).perp_orth X V

theorem orth_perp_inf (X : C.Ob) (U : C.Cut) :
    X.orth (X.perp U) = U ⊓ X.full :=
  (BackAPI.laws C).orth_perp X U

theorem perp_orth {X : C.Ob} {V : C.Back.Cut} (h : V ≤ X.back.full) :
    X.perp (X.orth V) = V := by rw [perp_orth_inf, inf_of_le_left h]

theorem orth_perp {X : C.Ob} {U : C.Cut} (h : U ≤ X.full) :
    X.orth (X.perp U) = U := by rw [orth_perp_inf, inf_of_le_left h]

@[simp] theorem back_id (X : C.Ob) : X.id.back = X.back.id :=
  (BackAPI.laws C).arr_id X

theorem back_incl [C.Ab] (X : C.Ob) (U : C.Cut) :
    (X.incl U).back = X.back.proj (X.perp U) :=
  (BackAPI.laws C).arr_incl X U

theorem back_proj [C.Ab] (X : C.Ob) (U : C.Cut) :
    (X.proj U).back = X.back.incl (X.perp U) :=
  (BackAPI.laws C).arr_proj X U

theorem back_fst (X Y : C.Ob) : (X.fst Y).back = X.back.inl Y.back :=
  (BackAPI.laws C).arr_fst X Y

theorem back_snd (X Y : C.Ob) : (X.snd Y).back = X.back.inr Y.back :=
  (BackAPI.laws C).arr_snd X Y

theorem len_perp [C.Length] {X : C.Ob} {U : C.Cut} (h : U ≤ X.full) :
    len (X.perp U) = X.rk - len U :=
  (BackAPI.laws C).len_perp h

variable [C.Tensor]

@[simp] theorem back_one : (1 : C.Ob).back = 1 :=
  (BackAPI.laws C).ob_one

theorem back_mul (X Y : C.Ob) : (X * Y).back = X.back * Y.back :=
  (BackAPI.laws C).ob_mul X Y

theorem back_swap (X Y : C.Ob) : (X.swap Y).back = Y.back.swap X.back :=
  (BackAPI.laws C).arr_swap X Y

end Ob

theorem Charge.back_perp (q : C.Charge) {X : C.Ob} {U : C.Cut} (h : U ≤ X.full) :
    q.back (X.perp U) = q.obj X - q U :=
  (BackAPI.laws C).charge_perp q h

namespace Arr

theorem back_on (f : C.Arr) : f.back :ₒ f.tgt.back ⟶ f.src.back :=
  (BackAPI.laws C).arr_on f

@[simp] theorem src_back (f : C.Arr) : f.back.src = f.tgt.back := f.back_on.src
@[simp] theorem tgt_back (f : C.Arr) : f.back.tgt = f.src.back := f.back_on.tgt

theorem back_comp_of_eq {f g : C.Arr} (h : f.tgt = g.src) :
    (g ⊚ f).back = f.back ⊚ g.back :=
  (BackAPI.laws C).arr_comp h

theorem back_add_of_par {f g : C.Arr} (h : f.Par g) :
    (f + g).back = f.back + g.back :=
  (BackAPI.laws C).arr_add h

theorem back_mul [C.Tensor] (f g : C.Arr) : (f * g).back = f.back * g.back :=
  (BackAPI.laws C).arr_mul f g

theorem perp_comap_of_le (f : C.Arr) {U : C.Cut} (h : U ≤ f.tgt.full) :
    f.src.perp (f.comap U) = f.back.map (f.tgt.perp U) :=
  (BackAPI.laws C).perp_comap f h

end Arr
end OAI.NumberTheory.BSD.RADCOM.Sheet
