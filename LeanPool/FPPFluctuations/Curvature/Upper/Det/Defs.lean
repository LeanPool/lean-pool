/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Zero.Defs
public import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Symmetry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation

/-! The restriction of adapted strip crossings to a transverse window (pl:1172). -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice Set
open CurvatureVariance.Infra.Percolation (latticeShift)

/-- Transverse position relative to the reference chord in the adapted chart. -/
noncomputable def UpperZeroFrame.transverse (b : UpperZeroFrame) (q : Vertex 1) : ℝ :=
  ((q.2 0 : ℝ) - b.slope * corColumn b.chart q / (1 + (b.chart : ℝ) * b.slope)) / b.gridWidth

/-- Physical strip edges having both endpoints in the transverse window. -/
noncomputable def UpperZeroFrame.windowEdges (b : UpperZeroFrame) (L : ℝ) : Set (Edge 1) :=
  corStripEdges b.chart 0 b.length ∩ corInternalEdges {q | |b.transverse q| ≤ L}

/-- The penalized crossing minimum restricted to the window. -/
noncomputable def UpperZeroFrame.windowCost (b : UpperZeroFrame) (μ : PtNorm 1)
    (φ : Fin 2 → ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) (L : ℝ) (ω : Config 1) : EReal :=
  ⨅ i : ℤ, ⨅ k : ℤ,
    ((corTimeIn (b.windowEdges L) ω (corVtx b.chart 0 i) (corVtx b.chart b.length k) : EReal) -
      (upperForm μ b.slope b.secant (point (corVtx b.chart b.length k - corVtx b.chart 0 i)) :
        EReal)) *
        ((1 / b.Q : ℝ) : EReal) +
      ((φ 0 (b.startHeight i - z 0) + φ 1 (b.endHeight k - z 1) : ℝ) : EReal)

/-- Half-turn exchanging the strip faces with integer transverse displacement `m`. -/
def upperDetRotate (k : ℤ) (N : ℕ) (m : ℤ) : latticeGraph 1 ≃g latticeGraph 1 :=
  (signedPermIso (σ := Equiv.refl _) (s := fun _ => -1) (fun _ => Or.inr rfl)).trans
    (latticeShift (corVtx k N m))

end FPPCurvature
