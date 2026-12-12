/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ExtriangulatedRealization.Criterion.Necessity
public import LeanPool.ExtriangulatedRealization.Criterion.TheoremA
public import LeanPool.ExtriangulatedRealization.Criterion.TheoremB
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_theoremA :
    ExtriangulatedRealization.Statement.TheoremA :=
  _root_.ExtriangulatedRealization.theoremA

public theorem problem_theoremB :
    ExtriangulatedRealization.Statement.TheoremB :=
  _root_.ExtriangulatedRealization.theoremB

public theorem problem_theoremB_necessity :
    ExtriangulatedRealization.Statement.TheoremBNecessity :=
  _root_.ExtriangulatedRealization.theoremB_necessity
