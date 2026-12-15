/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PlanarSeparator.PlanarSeparator.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_separator_theorem :
    PlanarSeparator.SeparatorTheorem :=
  _root_.PlanarSeparator.separator_theorem

public theorem problem_separator_theorem_induced :
    PlanarSeparator.SeparatorTheoremInduced :=
  _root_.PlanarSeparator.separator_theorem_induced

public theorem problem_sepTree_exists :
    PlanarSeparator.SepTreeExists :=
  _root_.PlanarSeparator.sepTree_exists

public theorem problem_square_sepTree_exists :
    PlanarSeparator.SquareSepTreeExists :=
  _root_.PlanarSeparator.square_sepTree_exists

public theorem problem_fill_bound :
    PlanarSeparator.FillBound :=
  _root_.PlanarSeparator.fill_bound

public theorem problem_planar_nested_dissection :
    PlanarSeparator.PlanarNestedDissection :=
  _root_.PlanarSeparator.planar_nested_dissection

public theorem problem_square_nested_dissection :
    PlanarSeparator.SquareNestedDissection :=
  _root_.PlanarSeparator.square_nested_dissection

public theorem problem_separator_machine :
    PlanarSeparator.SeparatorMachine :=
  _root_.PlanarSeparator.separator_machine
