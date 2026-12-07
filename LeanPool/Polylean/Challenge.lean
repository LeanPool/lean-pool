/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Polylean.UnitConjecture.GardamTheorem
public import LeanPool.Polylean.UnitConjecture.TorsionFree
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_torsionFree :
    LeanPool.Polylean.TorsionFree LeanPool.Polylean.P :=
  sorry

public theorem problem_GardamTheorem :
    ¬LeanPool.Polylean.UnitConjecture :=
  sorry
