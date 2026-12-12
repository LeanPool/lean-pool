/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.EcTateLean.Algebra.EllipticCurve.Model
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_isSingularPoint_singularPoint.{u} :
    ∀ {K : Type u} [Field K] [ECTate.PerfectRing K] (e : Model K),
      e.discr = 0 → e.isSingularPoint (Model.Field.singularPoint e) :=
  _root_.Model.Field.isSingularPoint_singularPoint
