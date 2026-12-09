/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FoZfc.Axioms
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_ext_induction.{u} :
    ∀ {V : Type u} [FirstOrder.ZFC.ModelEPUPIC V] {n : ℕ} {s : ℕ → V} {xs : Fin n → V}
      (ϕ : FirstOrder.Language.LZFC.BoundedFormula ℕ n) (emp : V),
      FirstOrder.ZFC.ExtIsEmptyset emp →
        ∀ (omega : V),
          FirstOrder.ZFC.ExtIsOmega omega →
            ϕ.Realize (FirstOrder.Language.BoundedFormula.replaceInitialValues s ![emp]) xs →
              (∀ (x : V),
                  ϕ.Realize (FirstOrder.Language.BoundedFormula.replaceInitialValues s ![x]) xs →
                    ∀ (y : V),
                      FirstOrder.ZFC.ExtIsSuccessor x y →
                        ϕ.Realize (FirstOrder.Language.BoundedFormula.replaceInitialValues s ![y])
                          xs) →
                ∀ (x : V),
                  x ∈ omega →
                    ϕ.Realize (FirstOrder.Language.BoundedFormula.replaceInitialValues s ![x]) xs :=
  _root_.FirstOrder.ZFC.ext_induction
