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
  sorry

public theorem problem_separator_theorem_induced :
    PlanarSeparator.SeparatorTheoremInduced :=
  sorry

public theorem problem_sepTree_exists :
    PlanarSeparator.SepTreeExists :=
  sorry

public theorem problem_square_sepTree_exists :
    PlanarSeparator.SquareSepTreeExists :=
  sorry

public theorem problem_fill_bound :
    PlanarSeparator.FillBound :=
  sorry

public theorem problem_planar_nested_dissection :
    PlanarSeparator.PlanarNestedDissection :=
  sorry

public theorem problem_square_nested_dissection :
    PlanarSeparator.SquareNestedDissection :=
  sorry

public theorem problem_separator_machine :
    PlanarSeparator.SeparatorMachine :=
  sorry
