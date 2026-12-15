/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-! # Riemannian fiber norm -/

/-- The normed additive group on a fiber induced by a Riemannian bundle. -/
public noncomputable abbrev CutoffRigidity.fiberNormedAddCommGroup :=
  @Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
