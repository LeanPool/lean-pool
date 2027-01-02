/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Exact
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Rectangle
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Cross

/-! Kernel of product of epis, in the right exact setting. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Arr.Epi
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.RightExact] [C.Reg] {f g : C.Arr}

theorem ker_mul_id_rect (ef : f.Epi) (Y : C.Ob) :
    (f * Y.id).ker = f.ker * Y.full := by
  exact ef.ker_mul_id Y

theorem ker_id_mul_rect (eg : g.Epi) (X : C.Ob) :
    (X.id * g).ker = X.full * g.ker := by
  exact eg.ker_id_mul X

theorem ker_mul_rect (ef : f.Epi) (eg : g.Epi) :
    (f*g).ker = f.ker * g.src.full ⊔ f.src.full * g.ker := by
  exact ef.ker_mul eg

end OAI.NumberTheory.BSD.RADCOM.Sheet.Arr.Epi
