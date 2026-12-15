/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Computability.TuringDegree
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_sup_mk :
    ∀ (f g : ℕ →. ℕ),
      Computability.TuringDegree.sup (toAntisymmetrization Computability.TuringReducible f)
          (toAntisymmetrization Computability.TuringReducible g) =
        toAntisymmetrization Computability.TuringReducible (f ⊕ g) :=
  _root_.Computability.TuringDegree.sup_mk
