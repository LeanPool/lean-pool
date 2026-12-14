/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Pt2
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SlopeCost
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SecondDiff
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.ScaleR
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle

/-!
# Definitions of the planar lattice formalization

The slope chart of the time constant and the fluctuation scale of the lattice drafts
(`paper-lattice/intrinsic.tex` l.99–106, `regularity.tex` l.117–121), in the vocabulary of the
`CurvatureVariance` library of Armstrong–Bou-Rabee (planar case `m = 1`). Design:
`notes/plan/LATTICE.md` §(d). The definitions are frozen anchors (author-approved with the lattice
roots, D-17), one per file
under `FPPFluctuations/Frozen/Lattice/Defs/`; this module re-exports them.
-/

/-! ## Equation lemmas of the frozen definitions

The equation lemmas (`X.eq_1`, `X.eq_def`) of the seven frozen definitions are generated here,
once. A module that unfolds a definition otherwise generates them itself, and two modules that
each did so cannot be imported together (`environment already contains
'FPPLattice.secondDiff.eq_1'`). Every lattice module that unfolds a frozen definition imports this
module (directly or through another lattice module). -/

public section

namespace FPPLattice

/-- Mentioning the equation lemmas of the frozen definitions generates them in this module. -/
theorem frozenDefs_equationLemmas :
    (@vtx.eq_1 = @vtx.eq_1 ∧ @vtx.eq_def = @vtx.eq_def) ∧
    (@pt2.eq_1 = @pt2.eq_1 ∧ @pt2.eq_def = @pt2.eq_def) ∧
    (@slopeCost.eq_1 = @slopeCost.eq_1 ∧ @slopeCost.eq_def = @slopeCost.eq_def) ∧
    (@secondDiff.eq_1 = @secondDiff.eq_1 ∧ @secondDiff.eq_def = @secondDiff.eq_def) ∧
    (@scaleR.eq_1 = @scaleR.eq_1 ∧ @scaleR.eq_def = @scaleR.eq_def) ∧
    (@minWeight.eq_1 = @minWeight.eq_1 ∧ @minWeight.eq_def = @minWeight.eq_def) ∧
    (@IsC1HolderOnCircle.eq_1 = @IsC1HolderOnCircle.eq_1 ∧
      @IsC1HolderOnCircle.eq_def = @IsC1HolderOnCircle.eq_def) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

end FPPLattice

end
