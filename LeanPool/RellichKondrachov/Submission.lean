/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.RellichKondrachov.Geometry.Manifold.Sobolev.ChartDataRiemannian
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open Bundle Manifold
open scoped Manifold NNReal ENNReal

public theorem problem_exists_riemannianFiniteChartData.{uE, uH, uM} :
    ∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H] {M : Type uM}
      [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
      [IsManifold I ⊤ M] [IsManifold I 1 M]
      [Bundle.RiemannianBundle.{uM, uE} fun (x : M) ↦ TangentSpace I x]
      [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
      [T2Space M] [CompactSpace M],
      Nonempty.{uM + 2}
        (RellichKondrachov.Geometry.Manifold.Sobolev.RiemannianFiniteChartData (M := M) I) :=
  _root_.RellichKondrachov.Geometry.Manifold.Sobolev.exists_riemannianFiniteChartData
