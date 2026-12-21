/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorChartCutoff
public import LeanPool.AtiyahSinger.Analysis.CompatibleChartGlobalSymbol

/-!
# Coordinate realization of a compatible chart symbol

The global chart symbol is its cutoff-weighted coordinate operator extended
by zero outside the common chart domain.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped Manifold ContDiff

/-- Evaluate a compatible chart symbol using the extended coordinate operator. -/
theorem compatibleChartGlobalSymbol_eq_extendedCoordinateOperator
    {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    {Source Target : M → Type*} [∀ x, AddCommGroup (Source x)] [∀ x, Module ℂ (Source x)]
    [∀ x, AddCommGroup (Target x)] [∀ x, Module ℂ (Target x)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    (A : SmoothComplexBundleAtlas (n := m) Source) (B : SmoothComplexBundleAtlas (n := m) Target)
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin m)))
    (input : AtlasChartCutoff A c) (output : AtlasChartCutoff B c)
    (p : SymbolFunction m (A.rank input.frameIndex) (B.rank output.frameIndex))
    (z : M) (ξ : CotangentFiber (n := m) z) :
    compatibleChartGlobalSymbol A B c input output p z ξ =
      input.extendedCoordinateOperator output z (p (c z) (covectorInChart c z ξ)) := rfl

end AtiyahSinger
