/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Neukirch.HilbertRamificationTheory
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_ramificationIdx_mul_inertiaDegOfIsGalois.{u_17, u_19} :
    ∀ {K : Type u_17} [Field K] [NumberField K]
      (p : Ideal (NumberField.RingOfIntegers K)) [p.IsMaximal] (L : Type u_19)
      [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
      Finset.card (α := Ideal (NumberField.RingOfIntegers L)) (NumberField.primesOver p L) *
          (NumberField.ramificationIdxOfIsGalois p L *
            NumberField.inertiaDegOfIsGalois p L) =
        Module.finrank K L :=
  _root_.NumberField.ramificationIdx_mul_inertiaDegOfIsGalois
