/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ConnesRigidity.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_theoremA.{v} :
    Connes.HasKazhdanPropertyT.{0, v} Connes.PaperPropertyT.elementaryGroup →
      ∃ (Γ₁ : Connes.CountableDiscreteGroup.{0}) (Γ₂ : Connes.CountableDiscreteGroup.{0}),
        Connes.HasKazhdanPropertyT.{0, v} Γ₁ ∧
          Connes.HasKazhdanPropertyT.{0, v} Γ₂ ∧
            Connes.IsICC.{0} Γ₁ ∧
              Connes.IsICC.{0} Γ₂ ∧
                Connes.TracialGroupFactorsIsomorphic.{0, 0} Γ₁ Γ₂ ∧
                  ¬Nonempty.{1}
                      (MulEquiv.{0, 0} (Connes.CountableDiscreteGroup.Carrier.{0} Γ₁)
                        (Connes.CountableDiscreteGroup.Carrier.{0} Γ₂)) :=
  _root_.Connes.theoremA
