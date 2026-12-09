/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.AndersonConjecture.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_anderson_main_theorem :
    Exists fun (R : Type) ↦
      Exists fun (_x : CommRing R) ↦
        Exists fun (_x_1 : IsLocalRing R) ↦
          Exists fun (_x_2 : IsNoetherianRing R) ↦
            And (IsWeaklyQuasiComplete R) (Not (IsQuasiComplete R)) :=
  _root_.anderson_main_theorem
