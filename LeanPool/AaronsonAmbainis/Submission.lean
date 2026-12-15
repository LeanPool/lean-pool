/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.AaronsonAmbainis.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_aaronson_ambainis :
    AaronsonAmbainis.PrintedConjecture :=
  _root_.AaronsonAmbainis.aaronson_ambainis

public theorem problem_aaronson_ambainis_explicit :
    AaronsonAmbainis.ExplicitBound :=
  _root_.AaronsonAmbainis.aaronson_ambainis_explicit

public theorem problem_aaronson_ambainis_pm :
    AaronsonAmbainis.ExplicitBoundPM :=
  _root_.AaronsonAmbainis.aaronson_ambainis_pm
