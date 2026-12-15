/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GoldbergSeymour
public import LeanPool.GoldbergSeymour.GeneralHighIndexElementary
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_goldbergSeymour.{u_1, u_2} :
    ∀ {V : Type u_1} {E : Type u_2} [Fintype V] [Fintype E]
      (G : GoldbergSeymour.LooplessMultigraph V E),
      GoldbergSeymour.ChromaticIndex G ≤
        Max.max (GoldbergSeymour.MaximumDegree G + 1) (GoldbergSeymour.DensityCeil G) :=
  _root_.GoldbergSeymour.goldbergSeymour

public theorem problem_GeneralHighIndexElementary.{u_1, u_2} :
    ∀ {V : Type u_1} {E : Type u_2} [Fintype V] [Fintype E]
      (G : GoldbergSeymour.LooplessMultigraph V E),
      GoldbergSeymour.MaximumDegree G + 2 ≤ GoldbergSeymour.ChromaticIndex G →
        GoldbergSeymour.Elementary G :=
  _root_.GoldbergSeymour.GeneralHighIndexElementary
