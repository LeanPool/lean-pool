/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Kit
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.ProductDefs
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.Product
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Exact

/-!
# Length on products in a query kit
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Ob Arr OAI.NumberTheory.HeckeWeil.AR

variable (s : Kit)

instance : s.N.ProductLength where
  len_one := by rw [← Rectangle.full_one, Ob.len_full, s.rk_one]
  len_mul {X Y U V} hu hv := by
    rw [← im_incl hu, ← im_incl hv, ← im_mul, len_im, len_im, len_im]
    have m := mono_incl X U
    have n := mono_incl Y V
    rw [(m.mul n).len_eq, m.len_eq, n.len_eq, src_mul, s.rk_mul]

instance : s.N.FlatRects := ProductLength.flatRects

end OAI.NumberTheory.BSD.RADCOM.C10
