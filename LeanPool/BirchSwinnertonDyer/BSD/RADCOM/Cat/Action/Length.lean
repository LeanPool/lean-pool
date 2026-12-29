/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Action.Rectangle
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Action.Measured
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.Product
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Maps.Sub

/-! # Lengths for actions -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Action
open OAI.NumberTheory.HeckeWeil.AR

variable {R N : Sheet} [R.Ab] [N.Ab] [N.Tensor] [N.Rectangle]
    [R.Length] [N.Length] [N.ProductLength]
    (a : R.Action N) [a.forget.LengthPreserving]

theorem rk_star (X : R.Ob) (Y : N.Ob) :
    (X ⋆[a] Y).rk = X.rk * Y.rk := by
  rwₒ [← a.forget.rk_ob, ob_star, Ob.rk_mul, Map.rk_ob]

theorem len_star_arr (f : R.Arr) (g : N.Arr) :
    len (f ⋆[a] g) = len f * len g := by
  rwₒ [← a.forget.len_arr, arr_star, Arr.len_mul, Map.len_arr]

theorem len_star_cut {X : R.Ob} {Y : N.Ob} {U V}
    (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    len (U ⋆[a] V) = len U * len V := by
  rwₒ [← a.forget.len_cut (X := X ⋆[a] Y), cut_star,
    Cut.len_mul (X := a.forget.ob X) (Y := Y), a.forget.len_cut (X := X)]

variable [N.PureRects]

theorem measured_right (Y : N.Ob) : (a.right Y).Measured (Length.charge R) Y.rk :=
  .of_obj fun X _ => a.rk_star X Y

theorem measured_left (X : R.Ob) : (a.left X).Measured (Length.charge R) X.rk :=
  .of_obj fun Y _ => (a.rk_star X Y).trans (mul_comm _ _)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Action
