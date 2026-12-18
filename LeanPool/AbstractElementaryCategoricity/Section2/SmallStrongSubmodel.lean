/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section1.LoewenheimSkolem

/-! # Small strong submodel -/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- `D(M) = {A ≤K M : ‖A‖ ≤ λ}` for `λ = LS(K)`, as a class of models that embed
strongly into `M` with the stated size bound. -/
def smallStrongSubmodel (K : AbstractElementaryClass.{u}) (M : Model K.τ) :
    Set (Model K.τ) :=
  {A | ∃ f : Language.Embedding K.τ A.carrier M.carrier,
    K.Strong f ∧ Model.card A ≤ ls K}

end
end AEC
