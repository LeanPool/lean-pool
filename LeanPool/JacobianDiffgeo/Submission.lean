/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.JacobianDiffgeo.CechCount.Final
public import LeanPool.JacobianDiffgeo.GenusSphereHeadline.Basic
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_genus_eq_zero_iff_homeo.{u_1} :
    ∀ {X : Type u_1} [TopologicalSpace X] [T2Space X] [CompactSpace X]
      [ConnectedSpace X] [ChartedSpace ℂ X]
      [IsManifold (modelWithCornersSelf ℂ ℂ) ⊤ X],
      genus X = 0 ↔ Nonempty.{max 1 (u_1 + 1)} (X ≃ₜ (↑(Metric.sphere (0 : EuclideanSpace ℝ
        (Fin 3)) 1) : Type)) :=
  _root_.genus_eq_zero_iff_homeo

public theorem problem_ofCurve_inj.{u_1} :
    ∀ {X : Type u_1} [TopologicalSpace X] [T2Space X]
      [CompactSpace X] [ConnectedSpace X] [ChartedSpace ℂ X]
      [IsManifold (modelWithCornersSelf ℂ ℂ) ⊤ X] (P : X),
      0 < genus X → Function.Injective (β := Jacobian X) (Jacobian.ofCurve P) :=
  _root_.Jacobian.ofCurve_inj
