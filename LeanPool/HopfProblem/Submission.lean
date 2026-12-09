/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.HopfProblem.MainTheorem.Core3
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_mathoverflow_1973 :
    ∃ (_atlas :
      ChartedSpace (EuclideanSpace ℂ (Fin 3)) (↑(Mathoverflow1973.unitSphere 6) : Type)),
      IsManifold (E := EuclideanSpace ℂ (Fin 3))
        (modelWithCornersSelf ℂ (EuclideanSpace ℂ (Fin 3))) 1
        (↑(Mathoverflow1973.unitSphere 6) : Type) :=
  _root_.Mathoverflow1973.mathoverflow_1973
