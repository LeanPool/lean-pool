/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CarlsonFunctions.Solution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_r_first_quadratic :
    ∀ (t β x y : ℂ),
      0 < x.re →
        0 < y.re →
          PalomarSnapshot.regR (2 * t) ![β, β] ![x, y] =
            2 ^ (1 - 2 * β) * (↑√Real.pi : ℂ) * (Complex.Gamma β)⁻¹ *
              PalomarSnapshot.regR t ![β + t, 1 / 2 - t] ![((x + y) / 2) ^ 2, x * y] :=
  _root_.PalomarSnapshot.r_first_quadratic

public theorem problem_joint_average_continuation.{u_1} :
    ∀ {ι : Type u_1} [Fintype ι] {D : Set ℂ},
      IsOpen D →
        Convex ℝ D →
          ∀ {f : ℂ → ℂ},
            AnalyticOnNhd ℂ f D →
              ∃ (G : (ι → ℂ) × (ι → ℂ) → ℂ),
                AnalyticOnNhd ℂ G {p : (ι → ℂ) × (ι → ℂ) | Set.range p.2 ⊆ D} ∧
                  ∀ (z : ι → ℂ),
                    Set.range z ⊆ D →
                      ∀ (b : ι → ℂ),
                        (∀ (i : ι), 0 < (b i).re) → G (b, z) = PalomarSnapshot.average b z f :=
  _root_.PalomarSnapshot.joint_average_continuation
