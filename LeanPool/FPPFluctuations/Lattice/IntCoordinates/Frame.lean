/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScCell.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reduced free cost and transverse coordinates

Subtract the linear cost of the actual lattice displacement and normalize by
the fluctuation scale as in `paper/lattice/intrinsic.tex`, lines 194–209.
-/

public section

namespace FPPLattice

open CurvatureVariance

/-- The free passage cost after linear centering and division by `q`. -/
@[expose] noncomputable def intFreeCost (μ : PtNorm 1) (t b q : ℝ) (_hq : 0 < q)
    (ω : Config 1) (x y : Vertex 1) : ℝ :=
  ((passageTime ω x y : ℝ) - scLinear μ t b (y - x)) / q

/-- The transverse coordinate of the lattice vertex with coordinates `a` and `i`. -/
@[expose] noncomputable def intSpace (t w : ℝ) (_hw : 0 < w) (a i : ℤ) : ℝ :=
  scCoordY t w (vtx a i)

/-- The change in normalized linear cost under a tilt of the secant coefficient. -/
theorem int_secant_tilt_eq (μ : PtNorm 1) {q w : ℝ} (hq : 0 < q) (hw : 0 < w)
    (t b γ : ℝ) (z : Vertex 1) :
    (scLinear μ t (b + γ * q / w) z - scLinear μ t b z) / q =
      γ * intSpace t w hw z.1 (z.2 0) := by
  simp only [scLinear, intSpace, scCoordY, vtx]
  field_simp [hq.ne', hw.ne']
  ring

end FPPLattice
