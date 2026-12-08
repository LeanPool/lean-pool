/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.Main.ExistsIsShapeNormOfAtomLtHalf
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.Main.IsShapeNormUnique
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Infra.Shape.Theorem

/-!
# The limit shape in planar first-passage percolation

Source: url:https://github.com/nitromannitol/FPP-Geodesics/blob/9e730be7ed4d18f8fbc5b5d78447c65f77e258cd/papers/simplified/Combined/paper.pdf
Authors: Scott Armstrong, Ahmed Bou-Rabee
Status: verified
Main declarations: `AhlbergHoffman.exists_isShapeNorm_of_atom_lt_half`,
  `AhlbergHoffman.Strict.Shape.exists_isShapeNorm_of_iid`, `AhlbergHoffman.isShapeNorm_unique`
Tags: first-passage percolation, limit shapes, Bernoulli bond percolation
MSC: 60K35, 82B43
-/
