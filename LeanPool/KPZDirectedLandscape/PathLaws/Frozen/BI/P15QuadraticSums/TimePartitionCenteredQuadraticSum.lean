/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P15QuadraticSums.TimePartition
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

/-! # Time partition centered quadratic sum -/

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

/-- The weighted sum of centered products of process increments over the partition. -/
noncomputable def TimePartition.centeredQuadraticSum
    {Ω ι : Type*} {T : ℝ≥0} (p : TimePartition T)
    (X : Set.Iic T → Ω → EuclideanSpace ℝ ι) (a : Matrix ι ι ℝ)
    (H : Set.Iic T → Ω → ℝ) (i j : ι) (ω : Ω) : ℝ :=
  ∑ k : Fin p.count, H (p.point k.castSucc) ω *
    ((X (p.point k.succ) ω i - X (p.point k.castSucc) ω i) *
      (X (p.point k.succ) ω j - X (p.point k.castSucc) ω j) -
      a i j * ((p.point k.succ).val - (p.point k.castSucc).val : ℝ))

end PathLaws

end
