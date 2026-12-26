/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Shape.Defs
public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs

/-! The adapted crossing kernel and the two endpoint penalties of pl:1055–1072. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The adapted strip crossing kernel `K_N(X,Y)` of pl:1058–1060 as an extended real, at origin `o`,
chart `σ`, strip `0 ≤ l ≤ N` (relative to `o`), integer heights `i, j`:
`(D_N(i,j) − ζ·(N − σ(j−i), j−i)) / Q`. -/
noncomputable def upperStripKernel (μ : PtNorm 1) (σ : ℤ) (t p Q : ℝ) (o : Vertex 1) (N : ℕ)
    (ω : Config 1) (i j : ℤ) : EReal :=
  ((corTime σ (corColumn σ o) (corColumn σ o + N) ω (o + corVtx σ 0 i) (o + corVtx σ N j) : EReal) -
    ((upperForm μ t p (point (corVtx σ N j - corVtx σ 0 i)) : ℝ) : EReal)) * ((1 / Q : ℝ) : EReal)

/-- (u:penmin) (pl:1061–1063): `U_N(a,b) = inf_{i,j} K_N + φ₁(X − a) + φ₂(Y − b)`,
`X = i/w'`, `Y = (j − tN/Λ)/w'`, `w' = w/Λ`, `Λ = 1 + σ t`. -/
noncomputable def upperPenalized (μ : PtNorm 1) (σ : ℤ) (t p Q w : ℝ) (o : Vertex 1) (N : ℕ)
    (φ₁ φ₂ : ℝ → ℝ) (ω : Config 1) (a b : ℝ) : EReal :=
  ⨅ i : ℤ, ⨅ j : ℤ, upperStripKernel μ σ t p Q o N ω i j +
    ((φ₁ ((i : ℝ) / (w / (1 + σ * t)) - a) +
      φ₂ (((j : ℝ) - t * N / (1 + σ * t)) / (w / (1 + σ * t)) - b) : ℝ) : EReal)

/-- The penalties (u:sympen), (u:asympen) (pl:1066–1072); `i = 0` first end, `i = 1` second end. -/
noncomputable def upperPenalty (μ : PtNorm 1) (mode : ScPenaltyChoice) (lam p wQ : ℝ) (i : Fin 2)
    (s : ℝ) : ℝ :=
  match mode with
  | .symm M => scPenSym M lam s
  | .asymm δ => scPenAsym (μ.val (pt2 0 1)) δ lam p wQ (if i = 0 then 1 else -1) s

end FPPCurvature
