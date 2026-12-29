/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.EI.IntProbe
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.EI.Unary
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.EI.FormPos

/-! Integral probe density for the one-block EI setting. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.QuadInt
open Energy

variable {I : Type} [Fintype I] [DecidableEq I] {β : Beta}

lemma le_of_sq {F G : β.Form I}
    (h : ∀ x : I → ℤ, (β.sq (fun i ↦ x i)).dot F ≤ (β.sq (fun i ↦ x i)).dot G) :
    F ≤ G :=
  Form.le_iff_quad_int.mpr (by simpa only [Beta.sq_dot] using h)

lemma eq_of_sq {F G : β.Form I}
    (h : ∀ x : I → ℤ, (β.sq (fun i ↦ x i)).dot F = (β.sq (fun i ↦ x i)).dot G) :
    F = G :=
  Form.ext_quad_int (by simpa only [Beta.sq_dot] using h)

end OAI.NumberTheory.BSD.RADCOM.C11.QuadInt
