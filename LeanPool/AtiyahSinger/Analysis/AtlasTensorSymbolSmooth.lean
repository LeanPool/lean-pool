/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.TensorAtlasSymbolSmooth

/-!
# Tensoring an arbitrary smooth punctured symbol

Public module ID: M0315.

The coefficient frame transitions and tensor coordinate maps preserve
smoothness of a general symbol. Covector linearity is unnecessary, so the
result applies to the homogeneous PDO coefficient symbols used in the
associated-sphere index argument.

Source: smooth tensor frames, SG III.13.6. The coordinate argument uses the
specified chart comparisons of TensorAtlasSymbolSmooth.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle
open scoped Manifold ContDiff TensorProduct

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {E F W : M → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
  [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
  [TopologicalSpace (TotalSpace Unit W)]

attribute [local instance] ComplexBundle.tensorTopology

/-- Tensoring with the given bundle identity preserves smoothness of any punctured symbol. -/
theorem IsSmoothOffZeroAtlasSymbol.tensorAtlasSymbol
    (A : SmoothComplexBundleAtlas (n := n) E)
    (B : SmoothComplexBundleAtlas (n := n) F)
    (C : SmoothComplexBundleAtlas (n := n) W)
    (c : AtlasSymbolFunction (n := n) E F)
    (hs : IsSmoothOffZeroAtlasSymbol A B c) :
    IsSmoothOffZeroAtlasSymbol (tensorSmoothAtlas A C) (tensorSmoothAtlas B C)
      (tensorAtlasSymbol (W := W) c) :=
  isSmoothOffZeroAtlasSymbol_tensorAtlasSymbol A B C c hs

end AtiyahSinger
