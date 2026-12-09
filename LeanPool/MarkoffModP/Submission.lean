/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MarkoffModP.BGS.Markoff.Assembly.ReductionSurjectivity
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_reduction_surjective_of_explicitBound :
    have p₀ := 35721 ^ 5 * 2 ^ 1547 * 32769 ^ 2 + 1;
    ∀ (p : ℕ),
      Nat.Prime p →
        p₀ ≤ p →
          Function.Surjective (α := (fun (X : Type) ↦ X) (BGS.Markoff.obj ↧ℕ)) (β :=
            (fun (X : Type) ↦ X) (BGS.Markoff.obj ↧(ZMod p)))
            (⇑(CategoryTheory.ConcreteCategory.hom (FC := TypeCat.Fun)
                  (BGS.Markoff.map (CommSemiRingCat.ofHom (Nat.castRingHom (ZMod p))))) :
              (fun (X : Type) ↦ X) (BGS.Markoff.obj ↧ℕ) →
                (fun (X : Type) ↦ X) (BGS.Markoff.obj ↧(ZMod p))) :=
  _root_.BGS.Markoff.reduction_surjective_of_explicitBound
