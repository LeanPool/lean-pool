/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Vtx

/-! The confined box crossing event of pl:2804–2807. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Each pair of sites in the face windows admits a confined strip crossing at the stated saving. -/
def boxEvent (μ : PtNorm 1) (t h : ℝ) (Adm : (x y : Vertex 1) → (latticeGraph 1).Walk x y → Prop)
    (B L₀ : ℝ) (l : ℕ) (a : ℤ) (l' : ℕ) : Set (Config 1) :=
  {ω | ∀ x y : Vertex 1, x.1 = a → y.1 = a + l' →
    |lineOffset t h x| ≤ (B + 2) * scaleW μ l t → |lineOffset t h y| ≤ (B + 2) * scaleW μ l t →
    ∃ π : (latticeGraph 1).Walk x y, Adm x y π ∧ IsStripWalk a (a + l') π ∧
      (∀ z ∈ π.support, |lineOffset t h z| ≤ L₀ * scaleW μ l t) ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ -((B + 1) * scaleR μ l t)}

end FPPCurvature
