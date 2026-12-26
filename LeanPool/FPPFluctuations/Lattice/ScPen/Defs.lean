/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScCell.Defs
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
public import LeanPool.FPPFluctuations.Lattice.Convex.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Operations

/-! The scaled strip frame, centered kernels and endpoint penalties of scales.tex. -/

public section

namespace FPPLattice

open CurvatureVariance

/-- Longitudinal and cost units and the reference direction of the scaled strip. -/
structure ScStripFrame where
  /-- Longitudinal length of the strip in lattice units. -/
  n : ℕ
  hn : 1 ≤ n
  /-- Reference slope about which the strip coordinates are centered. -/
  t : ℝ
  /-- Passage-time cost scale used to normalize the reduced cost. -/
  Q : ℝ
  hQ : 0 < Q

/-- Transverse width of the strip at the prescribed fluctuation scale. -/
@[expose] noncomputable def ScStripFrame.width (c : ScStripFrame) (μ : PtNorm 1) : ℝ :=
  scWidth μ c.n c.t c.Q

/-- Symmetric secant associated with the width of the strip frame. -/
@[expose] noncomputable def ScStripFrame.secant (c : ScStripFrame) (μ : PtNorm 1) : ℝ :=
  symmSecant μ c.t (c.width μ / c.n)

/-- Centered passage-time residual divided by the frame's fluctuation scale. -/
@[expose] noncomputable def ScStripFrame.reduced (c : ScStripFrame) (μ : PtNorm 1)
    (u v : Vertex 1) (cost : ℝ) : ℝ :=
  (cost - scLinear μ c.t (c.secant μ) (v - u)) / c.Q

/-- Initial height in units of the transverse strip width. -/
@[expose] noncomputable def ScStripFrame.startHeight (c : ScStripFrame) (μ : PtNorm 1) (i : ℤ) : ℝ
  :=
  (i : ℝ) / c.width μ

/-- Terminal height relative to the centerline, in units of the strip width. -/
@[expose] noncomputable def ScStripFrame.endHeight (c : ScStripFrame) (μ : PtNorm 1)
    (N : ℕ) (j : ℤ) : ℝ :=
  ((j : ℝ) - c.t * N) / c.width μ

/-- Unrestricted passage-time kernel between frame endpoints, centered and rescaled. -/
@[expose] noncomputable def ScStripFrame.freeKernel (c : ScStripFrame) (μ : PtNorm 1)
    (o : Vertex 1) (N : ℕ) (ω : Config 1) (i j : ℤ) : ℝ :=
  c.reduced μ (o + vtx 0 i) (o + vtx N j)
    (passageTime ω (o + vtx 0 i) (o + vtx N j) : ℝ)

/-- Strip cost with the same centering as the free kernel, retaining infinite time. -/
@[expose] noncomputable def ScStripFrame.stripKernel (c : ScStripFrame) (μ : PtNorm 1)
    (o : Vertex 1) (N : ℕ) (ω : Config 1) (i j : ℤ) : EReal :=
  ((stripTime o.1 (o.1 + (N : ℤ)) ω (o + vtx 0 i) (o + vtx N j) : EReal) -
    (scLinear μ c.t (c.secant μ) (vtx N (j - i)) : EReal)) * ((1 / c.Q : ℝ) : EReal)

/-- Symmetric smoothed absolute-value penalty of strength `M`. -/
@[expose] noncomputable def scPenSym (M lam s : ℝ) : ℝ :=
  M * Real.sqrt (lam ^ 2 + s ^ 2)

/-- Asymmetric smoothed penalty with a signed linear tilt. -/
@[expose] noncomputable def scPenAsym (mv δ lam p wQ σ s : ℝ) : ℝ :=
  wQ * ((mv - δ) * Real.sqrt (lam ^ 2 + s ^ 2) - σ * p * s)

/-- Parameter choice for the symmetric or tilted endpoint penalty. -/
inductive ScPenaltyChoice
  | symm (M : ℝ)
  | asymm (δ : ℝ)

/-- Endpoint penalty obtained by applying the chosen penalty form in the strip frame. -/
@[expose] noncomputable def ScStripFrame.penalty (c : ScStripFrame) (μ : PtNorm 1)
    (mode : ScPenaltyChoice) (lam : ℝ) (i : Fin 2) (s : ℝ) : ℝ :=
  match mode with
  | .symm M => scPenSym M lam s
  | .asymm δ => scPenAsym (μ.val (pt2 0 1)) δ lam (c.secant μ) (c.width μ / c.Q)
      (if i = 0 then 1 else -1) s

/-- Penalized strip kernel at a fixed pair of grid endpoints. -/
@[expose] noncomputable def ScStripFrame.penaltyPair (c : ScStripFrame) (μ : PtNorm 1)
    (o : Vertex 1) (N : ℕ) (φ : Fin 2 → ℝ → ℝ) (ω : Config 1)
    (z : EuclideanSpace ℝ (Fin 2)) (i j : ℤ) : EReal :=
  c.stripKernel μ o N ω i j +
    ((φ 0 (c.startHeight μ i - z 0) + φ 1 (c.endHeight μ N j - z 1) : ℝ) : EReal)

/-- Equation moll on the full configuration space. -/
@[expose] noncomputable def ScStripFrame.penalized (c : ScStripFrame) (μ : PtNorm 1)
    (o : Vertex 1) (N : ℕ) (φ : Fin 2 → ℝ → ℝ) (ω : Config 1)
    (z : EuclideanSpace ℝ (Fin 2)) : EReal :=
  ⨅ i : ℤ, ⨅ j : ℤ, c.penaltyPair μ o N φ ω z i j

end FPPLattice
