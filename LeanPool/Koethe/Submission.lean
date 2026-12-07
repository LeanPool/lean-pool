/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Koethe.Disproof
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_disproof.{u_2, u_3} :
    ¬∀ {R : Type u_2} [Ring R] {I : TwoSidedIdeal R},
        Koethe.IsNil I →
          ∀ (n : Type u_3) [Fintype n],
            @Koethe.IsNil _
              (@Matrix.instRing _ _ _ (fun (a b : n) ↦ Classical.propDecidable (a = b)) _)
              (TwoSidedIdeal (Matrix n n R)) _ (TwoSidedIdeal.matrix n I) :=
  _root_.Koethe.KotherConjecture.variants.general_matrix.disproof
