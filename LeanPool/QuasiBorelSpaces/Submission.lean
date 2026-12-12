/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.QuasiBorelSpaces.Hom
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_curry_uncurry.{u_1, u_2, u_3} :
    ∀ {A : Type u_1} {_x : QuasiBorelSpace A} {B : Type u_2} {_x_1 : QuasiBorelSpace B}
      {C : Type u_3} {_x_2 : QuasiBorelSpace C} (f : A →𝒒 B →𝒒 C), f.uncurry.curry = f :=
  _root_.QuasiBorelHom.curry_uncurry

public theorem problem_uncurry_curry.{u_1, u_2, u_3} :
    ∀ {A : Type u_1} {_x : QuasiBorelSpace A} {B : Type u_2} {_x_1 : QuasiBorelSpace B}
      {C : Type u_3} {_x_2 : QuasiBorelSpace C} (f : A × B →𝒒 C), f.curry.uncurry = f :=
  _root_.QuasiBorelHom.uncurry_curry
