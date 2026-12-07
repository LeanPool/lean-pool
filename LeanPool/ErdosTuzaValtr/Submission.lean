/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ErdosTuzaValtr.Main.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_main.{u_1} :
    ∀ {γ : Type u_1} [LinearOrder γ] (n : ℕ) (C : Config γ) (S : Finset γ),
      (n + 2).choose 2 + 2 ≤ S.card → C.HasNCap 4 S ∨ C.HasNGon (n + 3) S :=
  _root_.ErdosTuzaValtr.main

public theorem problem_main_lemma.{u_1} :
    ∀ {γ : Type u_1} [LinearOrder γ] (C : Config γ) (n : ℕ), C.MainGoal n :=
  _root_.Config.main_lemma
