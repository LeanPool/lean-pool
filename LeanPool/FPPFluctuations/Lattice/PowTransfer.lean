/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
public import LeanPool.FPPFluctuations.Lattice.PowDirect

/-! Movement distances and contact charges for transferring strict strip routes
(power.tex, lines 369–387; intrinsic.tex, lines 275–288). -/

public section

open scoped ENNReal

namespace FPPLattice

open CurvatureVariance

/-- The selected movement distance for either regime. -/
@[expose] noncomputable def powMovement (a : ℝ) (movementParameter : Option ℕ) (n : ℕ) : ℕ :=
  Option.getD movementParameter (powFirstMove a n)

/-- The total contact charge for irregular centers or configurations outside the good event. -/
@[expose] noncomputable def powLossCharge (μ : PtNorm 1) (n m K₀ : ℕ) (A a : ℝ)
    (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ)
    (G : Set (Config 1)) (lag : ℝ) (ω : Config 1) : ℝ≥0∞ :=
  open scoped Classical in
  2 * ∑' x : Vertex 1,
    let h := powMoveCharge n m x ω
    if (powCompetition n I₁ I₂ g₁ g₂ f).IsContact ω lag h x then
      ENNReal.ofReal h * ((if PowRegularFrom μ n x K₀ A a ((m : ℝ) / 100) ω then 0 else 1) +
        (if ω ∈ G then 0 else 1))
    else 0

end FPPLattice
