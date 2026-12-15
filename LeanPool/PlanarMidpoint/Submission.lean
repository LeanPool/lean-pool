/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PlanarMidpoint.MidpointRigidity
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_planar_dual_midpoint_rigidity :
    ∀ (Ω : Set PlanarMidpoint.E) (C : PlanarMidpoint.E → PlanarMidpoint.Coeff),
      IsOpen Ω →
        IsPreconnected Ω →
          ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) C Ω →
            PlanarMidpoint.LocalMidpointInvariance Ω C →
              ∃ (c : PlanarMidpoint.Coeff), ∀ p ∈ Ω, C p = c :=
  _root_.PlanarMidpoint.planar_dual_midpoint_rigidity
