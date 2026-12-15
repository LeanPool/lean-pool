/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Rupert.Cube
public import LeanPool.Rupert.Tetrahedron
public import LeanPool.Rupert.TriakisTetrahedron
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_rupert :
    IsRupert Cube.cube :=
  sorry

public theorem problem_rupert_2 :
    IsRupert Tetrahedron.vertices :=
  sorry

public theorem problem_rupert_3 :
    IsRupert TriakisTetrahedron.vertices :=
  sorry
