/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.PairJet.Rot
public import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.PairJet.Reduction

/-!
# Planar quartic torsion: Fourier expansion and torus average of pieces of the pair jet

Blueprint P, Part 11b (`stepP:p11b:pj-bin`, `stepP:p11b:pj-avg`): the pieces q4112 of the binomial
expansion are expanded as finite Fourier sums (`p11cPJLN_*` neutral terms, `p11cPJLC_*` charged
terms) and averaged over the torus; only the neutral terms contribute.
See `PairJet.Rot` for the table regeneration procedure.
-/

@[expose] public noncomputable section
open Set MeasureTheory Real Function Filter
open scoped Topology
namespace KAM.Planetary
open KAM.Planetary.OrbitJet

/-- Block 0 of the charge-zero Fourier monomials in the `q4112` pair-jet contribution. -/
def p11cPJLNQ4112Block0 (α ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  let αPow3 : ℂ := α ^ 3
  let ζ1Pow2 : ℂ := ζ1 ^ 2
  let ζb1Pow2 : ℂ := ζb1 ^ 2
  let αPow4 : ℂ := α ^ 4
  let αPow5 : ℂ := α ^ 5
  let αPow2 : ℂ := α ^ 2
  let ζb2Pow2 : ℂ := ζb2 ^ 2
  [
    ⟨(-13/8 : ℂ) * αPow3 * ζ1Pow2 * ζb1Pow2, 2, 2, 0, 0, 3, 0, 7⟩,
    ⟨(17/8 : ℂ) * αPow3 * ζ1Pow2 * ζb1Pow2, 2, 2, 0, 0, 2, 1, 7⟩,
    ⟨(-23/8 : ℂ) * αPow4 * ζ1Pow2 * ζb1Pow2, 2, 2, 0, 0, 2, 0, 7⟩,
    ⟨(17/8 : ℂ) * αPow3 * ζ1Pow2 * ζb1Pow2, 2, 2, 0, 0, 1, 2, 7⟩,
    ⟨(25/4 : ℂ) * αPow4 * ζ1Pow2 * ζb1Pow2, 2, 2, 0, 0, 1, 1, 7⟩,
    ⟨(-2 : ℂ) * αPow5 * ζ1Pow2 * ζb1Pow2, 2, 2, 0, 0, 1, 0, 7⟩,
    ⟨(-13/8 : ℂ) * αPow3 * ζ1Pow2 * ζb1Pow2, 2, 2, 0, 0, 0, 3, 7⟩,
    ⟨(-23/8 : ℂ) * αPow4 * ζ1Pow2 * ζb1Pow2, 2, 2, 0, 0, 0, 2, 7⟩,
    ⟨(-2 : ℂ) * αPow5 * ζ1Pow2 * ζb1Pow2, 2, 2, 0, 0, 0, 1, 7⟩,
    ⟨(5/2 : ℂ) * α ^ 6 * ζ1Pow2 * ζb1Pow2, 2, 2, 0, 0, 0, 0, 7⟩,
    ⟨(15/2 : ℂ) * αPow3 * ζ1Pow2 * ζb1 * ζb2, 2, 1, 0, 1, 3, 0, 7⟩,
    ⟨(-77/8 : ℂ) * αPow3 * ζ1Pow2 * ζb1 * ζb2, 2, 1, 0, 1, 2, 1, 7⟩,
    ⟨((-13/8 : ℂ) * αPow2 + (33/4 : ℂ) * αPow4) * ζ1Pow2 * ζb1 * ζb2, 2, 1, 0, 1, 2, 0, 7⟩,
    ⟨(-7/4 : ℂ) * αPow3 * ζ1Pow2 * ζb1 * ζb2, 2, 1, 0, 1, 1, 2, 7⟩,
    ⟨((-1 : ℂ) * αPow2 + (-9/4 : ℂ) * αPow4) * ζ1Pow2 * ζb1 * ζb2, 2, 1, 0, 1, 1, 1, 7⟩,
    ⟨((-4 : ℂ) * αPow3 + (-15/2 : ℂ) * αPow5) * ζ1Pow2 * ζb1 * ζb2, 2, 1, 0, 1, 1, 0, 7⟩,
    ⟨(11/8 : ℂ) * αPow3 * ζ1Pow2 * ζb1 * ζb2, 2, 1, 0, 1, 0, 3, 7⟩,
    ⟨((13/8 : ℂ) * αPow2 + (5/2 : ℂ) * αPow4) * ζ1Pow2 * ζb1 * ζb2, 2, 1, 0, 1, 0, 2, 7⟩,
    ⟨((5/2 : ℂ) * αPow3 + (3/2 : ℂ) * αPow5) * ζ1Pow2 * ζb1 * ζb2, 2, 1, 0, 1, 0, 1, 7⟩,
    ⟨(5/2 : ℂ) * αPow4 * ζ1Pow2 * ζb1 * ζb2, 2, 1, 0, 1, 0, 0, 7⟩,
    ⟨(-171/16 : ℂ) * αPow3 * ζ1Pow2 * ζb2Pow2, 2, 0, 0, 2, 3, 0, 7⟩,
    ⟨(69/16 : ℂ) * αPow3 * ζ1Pow2 * ζb2Pow2, 2, 0, 0, 2, 2, 1, 7⟩,
    ⟨((105/16 : ℂ) * αPow2 + (105/16 : ℂ) * αPow4) * ζ1Pow2 * ζb2Pow2, 2, 0, 0, 2, 2, 0, 7⟩,
    ⟨(11/16 : ℂ) * αPow3 * ζ1Pow2 * ζb2Pow2, 2, 0, 0, 2, 1, 2, 7⟩,
    ⟨((-1/8 : ℂ) * αPow2 + (-1/8 : ℂ) * αPow4) * ζ1Pow2 * ζb2Pow2, 2, 0, 0, 2, 1, 1, 7⟩,
    ⟨((-1/8 : ℂ) * α + (-3 : ℂ) * αPow3 + (-1/8 : ℂ) * αPow5) * ζ1Pow2 * ζb2Pow2, 2, 0, 0, 2, 1, 0,
        7⟩,
    ⟨(-5/16 : ℂ) * αPow3 * ζ1Pow2 * ζb2Pow2, 2, 0, 0, 2, 0, 3, 7⟩,
    ⟨((-11/16 : ℂ) * αPow2 + (-11/16 : ℂ) * αPow4) * ζ1Pow2 * ζb2Pow2, 2, 0, 0, 2, 0, 2, 7⟩,
    ⟨((-3/8 : ℂ) * α + (-1 : ℂ) * αPow3 + (-3/8 : ℂ) * αPow5) * ζ1Pow2 * ζb2Pow2, 2, 0, 0, 2, 0, 1,
        7⟩,
    ⟨((-1/4 : ℂ) * αPow2 + (-1/4 : ℂ) * αPow4) * ζ1Pow2 * ζb2Pow2, 2, 0, 0, 2, 0, 0, 7⟩,
    ⟨(11/8 : ℂ) * αPow3 * ζ1 * ζb1Pow2 * ζ2, 1, 2, 1, 0, 3, 0, 7⟩,
    ⟨(-7/4 : ℂ) * αPow3 * ζ1 * ζb1Pow2 * ζ2, 1, 2, 1, 0, 2, 1, 7⟩,
    ⟨((13/8 : ℂ) * αPow2 + (5/2 : ℂ) * αPow4) * ζ1 * ζb1Pow2 * ζ2, 1, 2, 1, 0, 2, 0, 7⟩,
    ⟨(-77/8 : ℂ) * αPow3 * ζ1 * ζb1Pow2 * ζ2, 1, 2, 1, 0, 1, 2, 7⟩,
    ⟨((-1 : ℂ) * αPow2 + (-9/4 : ℂ) * αPow4) * ζ1 * ζb1Pow2 * ζ2, 1, 2, 1, 0, 1, 1, 7⟩,
    ⟨((5/2 : ℂ) * αPow3 + (3/2 : ℂ) * αPow5) * ζ1 * ζb1Pow2 * ζ2, 1, 2, 1, 0, 1, 0, 7⟩]

/-- Block 1 of the charge-zero Fourier monomials in the `q4112` pair-jet contribution. -/
def p11cPJLNQ4112Block1 (α ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  let αPow3 : ℂ := α ^ 3
  let ζb1Pow2 : ℂ := ζb1 ^ 2
  let αPow2 : ℂ := α ^ 2
  let αPow4 : ℂ := α ^ 4
  let αPow5 : ℂ := α ^ 5
  let ζb2Pow2 : ℂ := ζb2 ^ 2
  let ζ2Pow2 : ℂ := ζ2 ^ 2
  [
    ⟨(15/2 : ℂ) * αPow3 * ζ1 * ζb1Pow2 * ζ2, 1, 2, 1, 0, 0, 3, 7⟩,
    ⟨((-13/8 : ℂ) * αPow2 + (33/4 : ℂ) * αPow4) * ζ1 * ζb1Pow2 * ζ2, 1, 2, 1, 0, 0, 2, 7⟩,
    ⟨((-4 : ℂ) * αPow3 + (-15/2 : ℂ) * αPow5) * ζ1 * ζb1Pow2 * ζ2, 1, 2, 1, 0, 0, 1, 7⟩,
    ⟨(5/2 : ℂ) * αPow4 * ζ1 * ζb1Pow2 * ζ2, 1, 2, 1, 0, 0, 0, 7⟩,
    ⟨(-6 : ℂ) * αPow3 * ζ1 * ζb1 * ζ2 * ζb2, 1, 1, 1, 1, 3, 0, 7⟩,
    ⟨(6 : ℂ) * αPow3 * ζ1 * ζb1 * ζ2 * ζb2, 1, 1, 1, 1, 2, 1, 7⟩,
    ⟨((-25/4 : ℂ) * αPow2 + (-25/4 : ℂ) * αPow4) * ζ1 * ζb1 * ζ2 * ζb2, 1, 1, 1, 1, 2, 0, 7⟩,
    ⟨(6 : ℂ) * αPow3 * ζ1 * ζb1 * ζ2 * ζb2, 1, 1, 1, 1, 1, 2, 7⟩,
    ⟨((31/2 : ℂ) * αPow2 + (31/2 : ℂ) * αPow4) * ζ1 * ζb1 * ζ2 * ζb2, 1, 1, 1, 1, 1, 1, 7⟩,
    ⟨((1 : ℂ) * α + (-8 : ℂ) * αPow3 + (1 : ℂ) * αPow5) * ζ1 * ζb1 * ζ2 * ζb2, 1, 1, 1, 1, 1, 0, 7⟩,
    ⟨(-6 : ℂ) * αPow3 * ζ1 * ζb1 * ζ2 * ζb2, 1, 1, 1, 1, 0, 3, 7⟩,
    ⟨((-25/4 : ℂ) * αPow2 + (-25/4 : ℂ) * αPow4) * ζ1 * ζb1 * ζ2 * ζb2, 1, 1, 1, 1, 0, 2, 7⟩,
    ⟨((1 : ℂ) * α + (-8 : ℂ) * αPow3 + (1 : ℂ) * αPow5) * ζ1 * ζb1 * ζ2 * ζb2, 1, 1, 1, 1, 0, 1, 7⟩,
    ⟨((3 : ℂ) * αPow2 + (3 : ℂ) * αPow4) * ζ1 * ζb1 * ζ2 * ζb2, 1, 1, 1, 1, 0, 0, 7⟩,
    ⟨(15/2 : ℂ) * αPow3 * ζ1 * ζ2 * ζb2Pow2, 1, 0, 1, 2, 3, 0, 7⟩,
    ⟨(-77/8 : ℂ) * αPow3 * ζ1 * ζ2 * ζb2Pow2, 1, 0, 1, 2, 2, 1, 7⟩,
    ⟨((33/4 : ℂ) * αPow2 + (-13/8 : ℂ) * αPow4) * ζ1 * ζ2 * ζb2Pow2, 1, 0, 1, 2, 2, 0, 7⟩,
    ⟨(-7/4 : ℂ) * αPow3 * ζ1 * ζ2 * ζb2Pow2, 1, 0, 1, 2, 1, 2, 7⟩,
    ⟨((-9/4 : ℂ) * αPow2 + (-1 : ℂ) * αPow4) * ζ1 * ζ2 * ζb2Pow2, 1, 0, 1, 2, 1, 1, 7⟩,
    ⟨((-15/2 : ℂ) * α + (-4 : ℂ) * αPow3) * ζ1 * ζ2 * ζb2Pow2, 1, 0, 1, 2, 1, 0, 7⟩,
    ⟨(11/8 : ℂ) * αPow3 * ζ1 * ζ2 * ζb2Pow2, 1, 0, 1, 2, 0, 3, 7⟩,
    ⟨((5/2 : ℂ) * αPow2 + (13/8 : ℂ) * αPow4) * ζ1 * ζ2 * ζb2Pow2, 1, 0, 1, 2, 0, 2, 7⟩,
    ⟨((3/2 : ℂ) * α + (5/2 : ℂ) * αPow3) * ζ1 * ζ2 * ζb2Pow2, 1, 0, 1, 2, 0, 1, 7⟩,
    ⟨(5/2 : ℂ) * αPow2 * ζ1 * ζ2 * ζb2Pow2, 1, 0, 1, 2, 0, 0, 7⟩,
    ⟨(-5/16 : ℂ) * αPow3 * ζb1Pow2 * ζ2Pow2, 0, 2, 2, 0, 3, 0, 7⟩,
    ⟨(11/16 : ℂ) * αPow3 * ζb1Pow2 * ζ2Pow2, 0, 2, 2, 0, 2, 1, 7⟩,
    ⟨((-11/16 : ℂ) * αPow2 + (-11/16 : ℂ) * αPow4) * ζb1Pow2 * ζ2Pow2, 0, 2, 2, 0, 2, 0, 7⟩,
    ⟨(69/16 : ℂ) * αPow3 * ζb1Pow2 * ζ2Pow2, 0, 2, 2, 0, 1, 2, 7⟩,
    ⟨((-1/8 : ℂ) * αPow2 + (-1/8 : ℂ) * αPow4) * ζb1Pow2 * ζ2Pow2, 0, 2, 2, 0, 1, 1, 7⟩,
    ⟨((-3/8 : ℂ) * α + (-1 : ℂ) * αPow3 + (-3/8 : ℂ) * αPow5) * ζb1Pow2 * ζ2Pow2, 0, 2, 2, 0, 1, 0,
        7⟩,
    ⟨(-171/16 : ℂ) * αPow3 * ζb1Pow2 * ζ2Pow2, 0, 2, 2, 0, 0, 3, 7⟩,
    ⟨((105/16 : ℂ) * αPow2 + (105/16 : ℂ) * αPow4) * ζb1Pow2 * ζ2Pow2, 0, 2, 2, 0, 0, 2, 7⟩,
    ⟨((-1/8 : ℂ) * α + (-3 : ℂ) * αPow3 + (-1/8 : ℂ) * αPow5) * ζb1Pow2 * ζ2Pow2, 0, 2, 2, 0, 0, 1,
        7⟩,
    ⟨((-1/4 : ℂ) * αPow2 + (-1/4 : ℂ) * αPow4) * ζb1Pow2 * ζ2Pow2, 0, 2, 2, 0, 0, 0, 7⟩,
    ⟨(11/8 : ℂ) * αPow3 * ζb1 * ζ2Pow2 * ζb2, 0, 1, 2, 1, 3, 0, 7⟩,
    ⟨(-7/4 : ℂ) * αPow3 * ζb1 * ζ2Pow2 * ζb2, 0, 1, 2, 1, 2, 1, 7⟩]

/-- Block 2 of the charge-zero Fourier monomials in the `q4112` pair-jet contribution. -/
def p11cPJLNQ4112Block2 (α _ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  let αPow2 : ℂ := α ^ 2
  let αPow4 : ℂ := α ^ 4
  let ζ2Pow2 : ℂ := ζ2 ^ 2
  let αPow3 : ℂ := α ^ 3
  let ζb2Pow2 : ℂ := ζb2 ^ 2
  [
    ⟨((5/2 : ℂ) * αPow2 + (13/8 : ℂ) * αPow4) * ζb1 * ζ2Pow2 * ζb2, 0, 1, 2, 1, 2, 0, 7⟩,
    ⟨(-77/8 : ℂ) * αPow3 * ζb1 * ζ2Pow2 * ζb2, 0, 1, 2, 1, 1, 2, 7⟩,
    ⟨((-9/4 : ℂ) * αPow2 + (-1 : ℂ) * αPow4) * ζb1 * ζ2Pow2 * ζb2, 0, 1, 2, 1, 1, 1, 7⟩,
    ⟨((3/2 : ℂ) * α + (5/2 : ℂ) * αPow3) * ζb1 * ζ2Pow2 * ζb2, 0, 1, 2, 1, 1, 0, 7⟩,
    ⟨(15/2 : ℂ) * αPow3 * ζb1 * ζ2Pow2 * ζb2, 0, 1, 2, 1, 0, 3, 7⟩,
    ⟨((33/4 : ℂ) * αPow2 + (-13/8 : ℂ) * αPow4) * ζb1 * ζ2Pow2 * ζb2, 0, 1, 2, 1, 0, 2, 7⟩,
    ⟨((-15/2 : ℂ) * α + (-4 : ℂ) * αPow3) * ζb1 * ζ2Pow2 * ζb2, 0, 1, 2, 1, 0, 1, 7⟩,
    ⟨(5/2 : ℂ) * αPow2 * ζb1 * ζ2Pow2 * ζb2, 0, 1, 2, 1, 0, 0, 7⟩,
    ⟨(-13/8 : ℂ) * αPow3 * ζ2Pow2 * ζb2Pow2, 0, 0, 2, 2, 3, 0, 7⟩,
    ⟨(17/8 : ℂ) * αPow3 * ζ2Pow2 * ζb2Pow2, 0, 0, 2, 2, 2, 1, 7⟩,
    ⟨(-23/8 : ℂ) * αPow2 * ζ2Pow2 * ζb2Pow2, 0, 0, 2, 2, 2, 0, 7⟩,
    ⟨(17/8 : ℂ) * αPow3 * ζ2Pow2 * ζb2Pow2, 0, 0, 2, 2, 1, 2, 7⟩,
    ⟨(25/4 : ℂ) * αPow2 * ζ2Pow2 * ζb2Pow2, 0, 0, 2, 2, 1, 1, 7⟩,
    ⟨(-2 : ℂ) * α * ζ2Pow2 * ζb2Pow2, 0, 0, 2, 2, 1, 0, 7⟩,
    ⟨(-13/8 : ℂ) * αPow3 * ζ2Pow2 * ζb2Pow2, 0, 0, 2, 2, 0, 3, 7⟩,
    ⟨(-23/8 : ℂ) * αPow2 * ζ2Pow2 * ζb2Pow2, 0, 0, 2, 2, 0, 2, 7⟩,
    ⟨(-2 : ℂ) * α * ζ2Pow2 * ζb2Pow2, 0, 0, 2, 2, 0, 1, 7⟩,
    ⟨(5/2 : ℂ) * ζ2Pow2 * ζb2Pow2, 0, 0, 2, 2, 0, 0, 7⟩]

/-- The charge-zero Fourier monomials in the `q4112` pair-jet contribution. -/
def p11cPJLNQ4112 (α ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  p11cPJLNQ4112Block0 α ζ1 ζb1 ζ2 ζb2 ++
    p11cPJLNQ4112Block1 α ζ1 ζb1 ζ2 ζb2 ++
    p11cPJLNQ4112Block2 α ζ1 ζb1 ζ2 ζb2

/-- Block 0 of the nonzero-charge Fourier monomials in the `q4112` pair-jet contribution. -/
def p11cPJLCQ4112Block0 (α ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  let αPow3 : ℂ := α ^ 3
  let ζ1Pow4 : ℂ := ζ1 ^ 4
  let αPow4 : ℂ := α ^ 4
  let αPow5 : ℂ := α ^ 5
  let ζ1Pow3 : ℂ := ζ1 ^ 3
  let αPow2 : ℂ := α ^ 2
  [
    ⟨(-9/32 : ℂ) * αPow3 * ζ1Pow4, 4, 0, 0, 0, 3, 0, 7⟩,
    ⟨(-21/32 : ℂ) * αPow3 * ζ1Pow4, 4, 0, 0, 0, 2, 1, 7⟩,
    ⟨(-3/16 : ℂ) * αPow4 * ζ1Pow4, 4, 0, 0, 0, 2, 0, 7⟩,
    ⟨(17/32 : ℂ) * αPow3 * ζ1Pow4, 4, 0, 0, 0, 1, 2, 7⟩,
    ⟨(11/8 : ℂ) * αPow4 * ζ1Pow4, 4, 0, 0, 0, 1, 1, 7⟩,
    ⟨(5/8 : ℂ) * αPow5 * ζ1Pow4, 4, 0, 0, 0, 1, 0, 7⟩,
    ⟨(-3/32 : ℂ) * αPow3 * ζ1Pow4, 4, 0, 0, 0, 0, 3, 7⟩,
    ⟨(-7/16 : ℂ) * αPow4 * ζ1Pow4, 4, 0, 0, 0, 0, 2, 7⟩,
    ⟨(-5/8 : ℂ) * αPow5 * ζ1Pow4, 4, 0, 0, 0, 0, 1, 7⟩,
    ⟨(-1/4 : ℂ) * α ^ 6 * ζ1Pow4, 4, 0, 0, 0, 0, 0, 7⟩,
    ⟨(21/16 : ℂ) * αPow3 * ζ1Pow3 * ζb1, 3, 1, 0, 0, 3, 0, 7⟩,
    ⟨(5/16 : ℂ) * αPow3 * ζ1Pow3 * ζb1, 3, 1, 0, 0, 2, 1, 7⟩,
    ⟨(5/2 : ℂ) * αPow4 * ζ1Pow3 * ζb1, 3, 1, 0, 0, 2, 0, 7⟩,
    ⟨(-37/16 : ℂ) * αPow3 * ζ1Pow3 * ζb1, 3, 1, 0, 0, 1, 2, 7⟩,
    ⟨(-7/2 : ℂ) * αPow4 * ζ1Pow3 * ζb1, 3, 1, 0, 0, 1, 1, 7⟩,
    ⟨(-15/4 : ℂ) * αPow5 * ζ1Pow3 * ζb1, 3, 1, 0, 0, 1, 0, 7⟩,
    ⟨(11/16 : ℂ) * αPow3 * ζ1Pow3 * ζb1, 3, 1, 0, 0, 0, 3, 7⟩,
    ⟨(2 : ℂ) * αPow4 * ζ1Pow3 * ζb1, 3, 1, 0, 0, 0, 2, 7⟩,
    ⟨(7/4 : ℂ) * αPow5 * ζ1Pow3 * ζb1, 3, 1, 0, 0, 0, 1, 7⟩,
    ⟨(1 : ℂ) * α ^ 6 * ζ1Pow3 * ζb1, 3, 1, 0, 0, 0, 0, 7⟩,
    ⟨(15/8 : ℂ) * αPow3 * ζ1Pow3 * ζ2, 3, 0, 1, 0, 3, 0, 7⟩,
    ⟨(1/2 : ℂ) * αPow3 * ζ1Pow3 * ζ2, 3, 0, 1, 0, 2, 1, 7⟩,
    ⟨((3/8 : ℂ) * αPow2 + (-2 : ℂ) * αPow4) * ζ1Pow3 * ζ2, 3, 0, 1, 0, 2, 0, 7⟩,
    ⟨(-21/8 : ℂ) * αPow3 * ζ1Pow3 * ζ2, 3, 0, 1, 0, 1, 2, 7⟩,
    ⟨((1 : ℂ) * αPow2 + (-11/4 : ℂ) * αPow4) * ζ1Pow3 * ζ2, 3, 0, 1, 0, 1, 1, 7⟩,
    ⟨((1/2 : ℂ) * αPow3 + (1/2 : ℂ) * αPow5) * ζ1Pow3 * ζ2, 3, 0, 1, 0, 1, 0, 7⟩,
    ⟨(3/4 : ℂ) * αPow3 * ζ1Pow3 * ζ2, 3, 0, 1, 0, 0, 3, 7⟩,
    ⟨((-3/8 : ℂ) * αPow2 + (9/4 : ℂ) * αPow4) * ζ1Pow3 * ζ2, 3, 0, 1, 0, 0, 2, 7⟩,
    ⟨((-1 : ℂ) * αPow3 + (3/2 : ℂ) * αPow5) * ζ1Pow3 * ζ2, 3, 0, 1, 0, 0, 1, 7⟩,
    ⟨(-1/2 : ℂ) * αPow4 * ζ1Pow3 * ζ2, 3, 0, 1, 0, 0, 0, 7⟩,
    ⟨(-45/8 : ℂ) * αPow3 * ζ1Pow3 * ζb2, 3, 0, 0, 1, 3, 0, 7⟩,
    ⟨(3/2 : ℂ) * αPow3 * ζ1Pow3 * ζb2, 3, 0, 0, 1, 2, 1, 7⟩,
    ⟨((3/8 : ℂ) * αPow2 + (6 : ℂ) * αPow4) * ζ1Pow3 * ζb2, 3, 0, 0, 1, 2, 0, 7⟩,
    ⟨(7/8 : ℂ) * αPow3 * ζ1Pow3 * ζb2, 3, 0, 0, 1, 1, 2, 7⟩,
    ⟨((1 : ℂ) * αPow2 + (1/4 : ℂ) * αPow4) * ζ1Pow3 * ζb2, 3, 0, 0, 1, 1, 1, 7⟩,
    ⟨((1/2 : ℂ) * αPow3 + (-3/2 : ℂ) * αPow5) * ζ1Pow3 * ζb2, 3, 0, 0, 1, 1, 0, 7⟩]

/-- Block 1 of the nonzero-charge Fourier monomials in the `q4112` pair-jet contribution. -/
def p11cPJLCQ4112Block1 (α ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  let αPow3 : ℂ := α ^ 3
  let ζ1Pow3 : ℂ := ζ1 ^ 3
  let αPow2 : ℂ := α ^ 2
  let αPow4 : ℂ := α ^ 4
  let αPow5 : ℂ := α ^ 5
  let ζ1Pow2 : ℂ := ζ1 ^ 2
  let ζ2Pow2 : ℂ := ζ2 ^ 2
  [
    ⟨(-1/4 : ℂ) * αPow3 * ζ1Pow3 * ζb2, 3, 0, 0, 1, 0, 3, 7⟩,
    ⟨((-3/8 : ℂ) * αPow2 + (-3/4 : ℂ) * αPow4) * ζ1Pow3 * ζb2, 3, 0, 0, 1, 0, 2, 7⟩,
    ⟨((-1 : ℂ) * αPow3 + (-1/2 : ℂ) * αPow5) * ζ1Pow3 * ζb2, 3, 0, 0, 1, 0, 1, 7⟩,
    ⟨(-1/2 : ℂ) * αPow4 * ζ1Pow3 * ζb2, 3, 0, 0, 1, 0, 0, 7⟩,
    ⟨(-5/2 : ℂ) * αPow3 * ζ1Pow2 * ζb1 * ζ2, 2, 1, 1, 0, 3, 0, 7⟩,
    ⟨(-1/8 : ℂ) * αPow3 * ζ1Pow2 * ζb1 * ζ2, 2, 1, 1, 0, 2, 1, 7⟩,
    ⟨((-13/8 : ℂ) * αPow2 + (-11/4 : ℂ) * αPow4) * ζ1Pow2 * ζb1 * ζ2, 2, 1, 1, 0, 2, 0, 7⟩,
    ⟨(33/4 : ℂ) * αPow3 * ζ1Pow2 * ζb1 * ζ2, 2, 1, 1, 0, 1, 2, 7⟩,
    ⟨((-1 : ℂ) * αPow2 + (43/4 : ℂ) * αPow4) * ζ1Pow2 * ζb1 * ζ2, 2, 1, 1, 0, 1, 1, 7⟩,
    ⟨((-4 : ℂ) * αPow3 + (5/2 : ℂ) * αPow5) * ζ1Pow2 * ζb1 * ζ2, 2, 1, 1, 0, 1, 0, 7⟩,
    ⟨(-33/8 : ℂ) * αPow3 * ζ1Pow2 * ζb1 * ζ2, 2, 1, 1, 0, 0, 3, 7⟩,
    ⟨((13/8 : ℂ) * αPow2 + (-15/2 : ℂ) * αPow4) * ζ1Pow2 * ζb1 * ζ2, 2, 1, 1, 0, 0, 2, 7⟩,
    ⟨((5/2 : ℂ) * αPow3 + (-9/2 : ℂ) * αPow5) * ζ1Pow2 * ζb1 * ζ2, 2, 1, 1, 0, 0, 1, 7⟩,
    ⟨(5/2 : ℂ) * αPow4 * ζ1Pow2 * ζb1 * ζ2, 2, 1, 1, 0, 0, 0, 7⟩,
    ⟨(-2 : ℂ) * αPow3 * ζ1Pow2 * ζ2Pow2, 2, 0, 2, 0, 3, 0, 7⟩,
    ⟨(3 : ℂ) * αPow3 * ζ1Pow2 * ζ2Pow2, 2, 0, 2, 0, 2, 1, 7⟩,
    ⟨((-47/16 : ℂ) * αPow2 + (29/16 : ℂ) * αPow4) * ζ1Pow2 * ζ2Pow2, 2, 0, 2, 0, 2, 0, 7⟩,
    ⟨(3 : ℂ) * αPow3 * ζ1Pow2 * ζ2Pow2, 2, 0, 2, 0, 1, 2, 7⟩,
    ⟨((-9/8 : ℂ) * αPow2 + (-9/8 : ℂ) * αPow4) * ζ1Pow2 * ζ2Pow2, 2, 0, 2, 0, 1, 1, 7⟩,
    ⟨((-1/8 : ℂ) * α + (2 : ℂ) * αPow3 + (-3/8 : ℂ) * αPow5) * ζ1Pow2 * ζ2Pow2, 2, 0, 2, 0, 1, 0,
        7⟩,
    ⟨(-2 : ℂ) * αPow3 * ζ1Pow2 * ζ2Pow2, 2, 0, 2, 0, 0, 3, 7⟩,
    ⟨((29/16 : ℂ) * αPow2 + (-47/16 : ℂ) * αPow4) * ζ1Pow2 * ζ2Pow2, 2, 0, 2, 0, 0, 2, 7⟩,
    ⟨((-3/8 : ℂ) * α + (2 : ℂ) * αPow3 + (-1/8 : ℂ) * αPow5) * ζ1Pow2 * ζ2Pow2, 2, 0, 2, 0, 0, 1,
        7⟩,
    ⟨((-1/4 : ℂ) * αPow2 + (-1/4 : ℂ) * αPow4) * ζ1Pow2 * ζ2Pow2, 2, 0, 2, 0, 0, 0, 7⟩,
    ⟨(129/16 : ℂ) * αPow3 * ζ1Pow2 * ζ2 * ζb2, 2, 0, 1, 1, 3, 0, 7⟩,
    ⟨(-151/16 : ℂ) * αPow3 * ζ1Pow2 * ζ2 * ζb2, 2, 0, 1, 1, 2, 1, 7⟩,
    ⟨((65/8 : ℂ) * αPow2 + (-45/8 : ℂ) * αPow4) * ζ1Pow2 * ζ2 * ζb2, 2, 0, 1, 1, 2, 0, 7⟩,
    ⟨(-33/16 : ℂ) * αPow3 * ζ1Pow2 * ζ2 * ζb2, 2, 0, 1, 1, 1, 2, 7⟩,
    ⟨((-17/4 : ℂ) * αPow2 + (11/4 : ℂ) * αPow4) * ζ1Pow2 * ζ2 * ζb2, 2, 0, 1, 1, 1, 1, 7⟩,
    ⟨((-1/4 : ℂ) * α + (-7 : ℂ) * αPow3 + (1/2 : ℂ) * αPow5) * ζ1Pow2 * ζ2 * ζb2, 2, 0, 1, 1, 1, 0,
        7⟩,
    ⟨(23/16 : ℂ) * αPow3 * ζ1Pow2 * ζ2 * ζb2, 2, 0, 1, 1, 0, 3, 7⟩,
    ⟨((13/8 : ℂ) * αPow2 + (19/8 : ℂ) * αPow4) * ζ1Pow2 * ζ2 * ζb2, 2, 0, 1, 1, 0, 2, 7⟩,
    ⟨((-3/4 : ℂ) * α + (3 : ℂ) * αPow3 + (1/2 : ℂ) * αPow5) * ζ1Pow2 * ζ2 * ζb2, 2, 0, 1, 1, 0, 1,
        7⟩,
    ⟨((-1/2 : ℂ) * αPow2 + (3/2 : ℂ) * αPow4) * ζ1Pow2 * ζ2 * ζb2, 2, 0, 1, 1, 0, 0, 7⟩,
    ⟨(11/16 : ℂ) * αPow3 * ζ1 * ζb1 ^ 3, 1, 3, 0, 0, 3, 0, 7⟩,
    ⟨(-37/16 : ℂ) * αPow3 * ζ1 * ζb1 ^ 3, 1, 3, 0, 0, 2, 1, 7⟩]

/-- Block 2 of the nonzero-charge Fourier monomials in the `q4112` pair-jet contribution. -/
def p11cPJLCQ4112Block2 (α ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  let αPow4 : ℂ := α ^ 4
  let ζb1Pow3 : ℂ := ζb1 ^ 3
  let αPow3 : ℂ := α ^ 3
  let αPow5 : ℂ := α ^ 5
  let ζb1Pow2 : ℂ := ζb1 ^ 2
  let αPow2 : ℂ := α ^ 2
  let ζ2Pow2 : ℂ := ζ2 ^ 2
  let ζb2Pow2 : ℂ := ζb2 ^ 2
  [
    ⟨(2 : ℂ) * αPow4 * ζ1 * ζb1Pow3, 1, 3, 0, 0, 2, 0, 7⟩,
    ⟨(5/16 : ℂ) * αPow3 * ζ1 * ζb1Pow3, 1, 3, 0, 0, 1, 2, 7⟩,
    ⟨(-7/2 : ℂ) * αPow4 * ζ1 * ζb1Pow3, 1, 3, 0, 0, 1, 1, 7⟩,
    ⟨(7/4 : ℂ) * αPow5 * ζ1 * ζb1Pow3, 1, 3, 0, 0, 1, 0, 7⟩,
    ⟨(21/16 : ℂ) * αPow3 * ζ1 * ζb1Pow3, 1, 3, 0, 0, 0, 3, 7⟩,
    ⟨(5/2 : ℂ) * αPow4 * ζ1 * ζb1Pow3, 1, 3, 0, 0, 0, 2, 7⟩,
    ⟨(-15/4 : ℂ) * αPow5 * ζ1 * ζb1Pow3, 1, 3, 0, 0, 0, 1, 7⟩,
    ⟨(1 : ℂ) * α ^ 6 * ζ1 * ζb1Pow3, 1, 3, 0, 0, 0, 0, 7⟩,
    ⟨(-33/8 : ℂ) * αPow3 * ζ1 * ζb1Pow2 * ζb2, 1, 2, 0, 1, 3, 0, 7⟩,
    ⟨(33/4 : ℂ) * αPow3 * ζ1 * ζb1Pow2 * ζb2, 1, 2, 0, 1, 2, 1, 7⟩,
    ⟨((13/8 : ℂ) * αPow2 + (-15/2 : ℂ) * αPow4) * ζ1 * ζb1Pow2 * ζb2, 1, 2, 0, 1, 2, 0, 7⟩,
    ⟨(-1/8 : ℂ) * αPow3 * ζ1 * ζb1Pow2 * ζb2, 1, 2, 0, 1, 1, 2, 7⟩,
    ⟨((-1 : ℂ) * αPow2 + (43/4 : ℂ) * αPow4) * ζ1 * ζb1Pow2 * ζb2, 1, 2, 0, 1, 1, 1, 7⟩,
    ⟨((5/2 : ℂ) * αPow3 + (-9/2 : ℂ) * αPow5) * ζ1 * ζb1Pow2 * ζb2, 1, 2, 0, 1, 1, 0, 7⟩,
    ⟨(-5/2 : ℂ) * αPow3 * ζ1 * ζb1Pow2 * ζb2, 1, 2, 0, 1, 0, 3, 7⟩,
    ⟨((-13/8 : ℂ) * αPow2 + (-11/4 : ℂ) * αPow4) * ζ1 * ζb1Pow2 * ζb2, 1, 2, 0, 1, 0, 2, 7⟩,
    ⟨((-4 : ℂ) * αPow3 + (5/2 : ℂ) * αPow5) * ζ1 * ζb1Pow2 * ζb2, 1, 2, 0, 1, 0, 1, 7⟩,
    ⟨(5/2 : ℂ) * αPow4 * ζ1 * ζb1Pow2 * ζb2, 1, 2, 0, 1, 0, 0, 7⟩,
    ⟨(23/16 : ℂ) * αPow3 * ζ1 * ζb1 * ζ2Pow2, 1, 1, 2, 0, 3, 0, 7⟩,
    ⟨(-33/16 : ℂ) * αPow3 * ζ1 * ζb1 * ζ2Pow2, 1, 1, 2, 0, 2, 1, 7⟩,
    ⟨((19/8 : ℂ) * αPow2 + (13/8 : ℂ) * αPow4) * ζ1 * ζb1 * ζ2Pow2, 1, 1, 2, 0, 2, 0, 7⟩,
    ⟨(-151/16 : ℂ) * αPow3 * ζ1 * ζb1 * ζ2Pow2, 1, 1, 2, 0, 1, 2, 7⟩,
    ⟨((11/4 : ℂ) * αPow2 + (-17/4 : ℂ) * αPow4) * ζ1 * ζb1 * ζ2Pow2, 1, 1, 2, 0, 1, 1, 7⟩,
    ⟨((1/2 : ℂ) * α + (3 : ℂ) * αPow3 + (-3/4 : ℂ) * αPow5) * ζ1 * ζb1 * ζ2Pow2, 1, 1, 2, 0, 1, 0,
        7⟩,
    ⟨(129/16 : ℂ) * αPow3 * ζ1 * ζb1 * ζ2Pow2, 1, 1, 2, 0, 0, 3, 7⟩,
    ⟨((-45/8 : ℂ) * αPow2 + (65/8 : ℂ) * αPow4) * ζ1 * ζb1 * ζ2Pow2, 1, 1, 2, 0, 0, 2, 7⟩,
    ⟨((1/2 : ℂ) * α + (-7 : ℂ) * αPow3 + (-1/4 : ℂ) * αPow5) * ζ1 * ζb1 * ζ2Pow2, 1, 1, 2, 0, 0, 1,
        7⟩,
    ⟨((3/2 : ℂ) * αPow2 + (-1/2 : ℂ) * αPow4) * ζ1 * ζb1 * ζ2Pow2, 1, 1, 2, 0, 0, 0, 7⟩,
    ⟨(129/16 : ℂ) * αPow3 * ζ1 * ζb1 * ζb2Pow2, 1, 1, 0, 2, 3, 0, 7⟩,
    ⟨(-151/16 : ℂ) * αPow3 * ζ1 * ζb1 * ζb2Pow2, 1, 1, 0, 2, 2, 1, 7⟩,
    ⟨((-45/8 : ℂ) * αPow2 + (65/8 : ℂ) * αPow4) * ζ1 * ζb1 * ζb2Pow2, 1, 1, 0, 2, 2, 0, 7⟩,
    ⟨(-33/16 : ℂ) * αPow3 * ζ1 * ζb1 * ζb2Pow2, 1, 1, 0, 2, 1, 2, 7⟩,
    ⟨((11/4 : ℂ) * αPow2 + (-17/4 : ℂ) * αPow4) * ζ1 * ζb1 * ζb2Pow2, 1, 1, 0, 2, 1, 1, 7⟩,
    ⟨((1/2 : ℂ) * α + (-7 : ℂ) * αPow3 + (-1/4 : ℂ) * αPow5) * ζ1 * ζb1 * ζb2Pow2, 1, 1, 0, 2, 1,
        0, 7⟩,
    ⟨(23/16 : ℂ) * αPow3 * ζ1 * ζb1 * ζb2Pow2, 1, 1, 0, 2, 0, 3, 7⟩,
    ⟨((19/8 : ℂ) * αPow2 + (13/8 : ℂ) * αPow4) * ζ1 * ζb1 * ζb2Pow2, 1, 1, 0, 2, 0, 2, 7⟩]

/-- Block 3 of the nonzero-charge Fourier monomials in the `q4112` pair-jet contribution. -/
def p11cPJLCQ4112Block3 (α ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  let αPow3 : ℂ := α ^ 3
  let αPow2 : ℂ := α ^ 2
  let αPow4 : ℂ := α ^ 4
  let ζ2Pow3 : ℂ := ζ2 ^ 3
  let ζ2Pow2 : ℂ := ζ2 ^ 2
  let ζb2Pow3 : ℂ := ζb2 ^ 3
  let ζb1Pow4 : ℂ := ζb1 ^ 4
  [
    ⟨((1/2 : ℂ) * α + (3 : ℂ) * αPow3 + (-3/4 : ℂ) * α ^ 5) * ζ1 * ζb1 * ζb2 ^ 2, 1, 1, 0, 2, 0, 1,
        7⟩,
    ⟨((3/2 : ℂ) * αPow2 + (-1/2 : ℂ) * αPow4) * ζ1 * ζb1 * ζb2 ^ 2, 1, 1, 0, 2, 0, 0, 7⟩,
    ⟨(3/4 : ℂ) * αPow3 * ζ1 * ζ2Pow3, 1, 0, 3, 0, 3, 0, 7⟩,
    ⟨(-21/8 : ℂ) * αPow3 * ζ1 * ζ2Pow3, 1, 0, 3, 0, 2, 1, 7⟩,
    ⟨((9/4 : ℂ) * αPow2 + (-3/8 : ℂ) * αPow4) * ζ1 * ζ2Pow3, 1, 0, 3, 0, 2, 0, 7⟩,
    ⟨(1/2 : ℂ) * αPow3 * ζ1 * ζ2Pow3, 1, 0, 3, 0, 1, 2, 7⟩,
    ⟨((-11/4 : ℂ) * αPow2 + (1 : ℂ) * αPow4) * ζ1 * ζ2Pow3, 1, 0, 3, 0, 1, 1, 7⟩,
    ⟨((3/2 : ℂ) * α + (-1 : ℂ) * αPow3) * ζ1 * ζ2Pow3, 1, 0, 3, 0, 1, 0, 7⟩,
    ⟨(15/8 : ℂ) * αPow3 * ζ1 * ζ2Pow3, 1, 0, 3, 0, 0, 3, 7⟩,
    ⟨((-2 : ℂ) * αPow2 + (3/8 : ℂ) * αPow4) * ζ1 * ζ2Pow3, 1, 0, 3, 0, 0, 2, 7⟩,
    ⟨((1/2 : ℂ) * α + (1/2 : ℂ) * αPow3) * ζ1 * ζ2Pow3, 1, 0, 3, 0, 0, 1, 7⟩,
    ⟨(-1/2 : ℂ) * αPow2 * ζ1 * ζ2Pow3, 1, 0, 3, 0, 0, 0, 7⟩,
    ⟨(-33/8 : ℂ) * αPow3 * ζ1 * ζ2Pow2 * ζb2, 1, 0, 2, 1, 3, 0, 7⟩,
    ⟨(33/4 : ℂ) * αPow3 * ζ1 * ζ2Pow2 * ζb2, 1, 0, 2, 1, 2, 1, 7⟩,
    ⟨((-15/2 : ℂ) * αPow2 + (13/8 : ℂ) * αPow4) * ζ1 * ζ2Pow2 * ζb2, 1, 0, 2, 1, 2, 0, 7⟩,
    ⟨(-1/8 : ℂ) * αPow3 * ζ1 * ζ2Pow2 * ζb2, 1, 0, 2, 1, 1, 2, 7⟩,
    ⟨((43/4 : ℂ) * αPow2 + (-1 : ℂ) * αPow4) * ζ1 * ζ2Pow2 * ζb2, 1, 0, 2, 1, 1, 1, 7⟩,
    ⟨((-9/2 : ℂ) * α + (5/2 : ℂ) * αPow3) * ζ1 * ζ2Pow2 * ζb2, 1, 0, 2, 1, 1, 0, 7⟩,
    ⟨(-5/2 : ℂ) * αPow3 * ζ1 * ζ2Pow2 * ζb2, 1, 0, 2, 1, 0, 3, 7⟩,
    ⟨((-11/4 : ℂ) * αPow2 + (-13/8 : ℂ) * αPow4) * ζ1 * ζ2Pow2 * ζb2, 1, 0, 2, 1, 0, 2, 7⟩,
    ⟨((5/2 : ℂ) * α + (-4 : ℂ) * αPow3) * ζ1 * ζ2Pow2 * ζb2, 1, 0, 2, 1, 0, 1, 7⟩,
    ⟨(5/2 : ℂ) * αPow2 * ζ1 * ζ2Pow2 * ζb2, 1, 0, 2, 1, 0, 0, 7⟩,
    ⟨(-45/8 : ℂ) * αPow3 * ζ1 * ζb2Pow3, 1, 0, 0, 3, 3, 0, 7⟩,
    ⟨(3/2 : ℂ) * αPow3 * ζ1 * ζb2Pow3, 1, 0, 0, 3, 2, 1, 7⟩,
    ⟨((6 : ℂ) * αPow2 + (3/8 : ℂ) * αPow4) * ζ1 * ζb2Pow3, 1, 0, 0, 3, 2, 0, 7⟩,
    ⟨(7/8 : ℂ) * αPow3 * ζ1 * ζb2Pow3, 1, 0, 0, 3, 1, 2, 7⟩,
    ⟨((1/4 : ℂ) * αPow2 + (1 : ℂ) * αPow4) * ζ1 * ζb2Pow3, 1, 0, 0, 3, 1, 1, 7⟩,
    ⟨((-3/2 : ℂ) * α + (1/2 : ℂ) * αPow3) * ζ1 * ζb2Pow3, 1, 0, 0, 3, 1, 0, 7⟩,
    ⟨(-1/4 : ℂ) * αPow3 * ζ1 * ζb2Pow3, 1, 0, 0, 3, 0, 3, 7⟩,
    ⟨((-3/4 : ℂ) * αPow2 + (-3/8 : ℂ) * αPow4) * ζ1 * ζb2Pow3, 1, 0, 0, 3, 0, 2, 7⟩,
    ⟨((-1/2 : ℂ) * α + (-1 : ℂ) * αPow3) * ζ1 * ζb2Pow3, 1, 0, 0, 3, 0, 1, 7⟩,
    ⟨(-1/2 : ℂ) * αPow2 * ζ1 * ζb2Pow3, 1, 0, 0, 3, 0, 0, 7⟩,
    ⟨(-3/32 : ℂ) * αPow3 * ζb1Pow4, 0, 4, 0, 0, 3, 0, 7⟩,
    ⟨(17/32 : ℂ) * αPow3 * ζb1Pow4, 0, 4, 0, 0, 2, 1, 7⟩,
    ⟨(-7/16 : ℂ) * αPow4 * ζb1Pow4, 0, 4, 0, 0, 2, 0, 7⟩,
    ⟨(-21/32 : ℂ) * αPow3 * ζb1Pow4, 0, 4, 0, 0, 1, 2, 7⟩]

/-- Block 4 of the nonzero-charge Fourier monomials in the `q4112` pair-jet contribution. -/
def p11cPJLCQ4112Block4 (α _ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  let αPow4 : ℂ := α ^ 4
  let ζb1Pow4 : ℂ := ζb1 ^ 4
  let αPow5 : ℂ := α ^ 5
  let αPow3 : ℂ := α ^ 3
  let ζb1Pow3 : ℂ := ζb1 ^ 3
  let αPow2 : ℂ := α ^ 2
  let ζb1Pow2 : ℂ := ζb1 ^ 2
  [
    ⟨(11/8 : ℂ) * αPow4 * ζb1Pow4, 0, 4, 0, 0, 1, 1, 7⟩,
    ⟨(-5/8 : ℂ) * αPow5 * ζb1Pow4, 0, 4, 0, 0, 1, 0, 7⟩,
    ⟨(-9/32 : ℂ) * αPow3 * ζb1Pow4, 0, 4, 0, 0, 0, 3, 7⟩,
    ⟨(-3/16 : ℂ) * αPow4 * ζb1Pow4, 0, 4, 0, 0, 0, 2, 7⟩,
    ⟨(5/8 : ℂ) * αPow5 * ζb1Pow4, 0, 4, 0, 0, 0, 1, 7⟩,
    ⟨(-1/4 : ℂ) * α ^ 6 * ζb1Pow4, 0, 4, 0, 0, 0, 0, 7⟩,
    ⟨(-1/4 : ℂ) * αPow3 * ζb1Pow3 * ζ2, 0, 3, 1, 0, 3, 0, 7⟩,
    ⟨(7/8 : ℂ) * αPow3 * ζb1Pow3 * ζ2, 0, 3, 1, 0, 2, 1, 7⟩,
    ⟨((-3/8 : ℂ) * αPow2 + (-3/4 : ℂ) * αPow4) * ζb1Pow3 * ζ2, 0, 3, 1, 0, 2, 0, 7⟩,
    ⟨(3/2 : ℂ) * αPow3 * ζb1Pow3 * ζ2, 0, 3, 1, 0, 1, 2, 7⟩,
    ⟨((1 : ℂ) * αPow2 + (1/4 : ℂ) * αPow4) * ζb1Pow3 * ζ2, 0, 3, 1, 0, 1, 1, 7⟩,
    ⟨((-1 : ℂ) * αPow3 + (-1/2 : ℂ) * αPow5) * ζb1Pow3 * ζ2, 0, 3, 1, 0, 1, 0, 7⟩,
    ⟨(-45/8 : ℂ) * αPow3 * ζb1Pow3 * ζ2, 0, 3, 1, 0, 0, 3, 7⟩,
    ⟨((3/8 : ℂ) * αPow2 + (6 : ℂ) * αPow4) * ζb1Pow3 * ζ2, 0, 3, 1, 0, 0, 2, 7⟩,
    ⟨((1/2 : ℂ) * αPow3 + (-3/2 : ℂ) * αPow5) * ζb1Pow3 * ζ2, 0, 3, 1, 0, 0, 1, 7⟩,
    ⟨(-1/2 : ℂ) * αPow4 * ζb1Pow3 * ζ2, 0, 3, 1, 0, 0, 0, 7⟩,
    ⟨(3/4 : ℂ) * αPow3 * ζb1Pow3 * ζb2, 0, 3, 0, 1, 3, 0, 7⟩,
    ⟨(-21/8 : ℂ) * αPow3 * ζb1Pow3 * ζb2, 0, 3, 0, 1, 2, 1, 7⟩,
    ⟨((-3/8 : ℂ) * αPow2 + (9/4 : ℂ) * αPow4) * ζb1Pow3 * ζb2, 0, 3, 0, 1, 2, 0, 7⟩,
    ⟨(1/2 : ℂ) * αPow3 * ζb1Pow3 * ζb2, 0, 3, 0, 1, 1, 2, 7⟩,
    ⟨((1 : ℂ) * αPow2 + (-11/4 : ℂ) * αPow4) * ζb1Pow3 * ζb2, 0, 3, 0, 1, 1, 1, 7⟩,
    ⟨((-1 : ℂ) * αPow3 + (3/2 : ℂ) * αPow5) * ζb1Pow3 * ζb2, 0, 3, 0, 1, 1, 0, 7⟩,
    ⟨(15/8 : ℂ) * αPow3 * ζb1Pow3 * ζb2, 0, 3, 0, 1, 0, 3, 7⟩,
    ⟨((3/8 : ℂ) * αPow2 + (-2 : ℂ) * αPow4) * ζb1Pow3 * ζb2, 0, 3, 0, 1, 0, 2, 7⟩,
    ⟨((1/2 : ℂ) * αPow3 + (1/2 : ℂ) * αPow5) * ζb1Pow3 * ζb2, 0, 3, 0, 1, 0, 1, 7⟩,
    ⟨(-1/2 : ℂ) * αPow4 * ζb1Pow3 * ζb2, 0, 3, 0, 1, 0, 0, 7⟩,
    ⟨(23/16 : ℂ) * αPow3 * ζb1Pow2 * ζ2 * ζb2, 0, 2, 1, 1, 3, 0, 7⟩,
    ⟨(-33/16 : ℂ) * αPow3 * ζb1Pow2 * ζ2 * ζb2, 0, 2, 1, 1, 2, 1, 7⟩,
    ⟨((13/8 : ℂ) * αPow2 + (19/8 : ℂ) * αPow4) * ζb1Pow2 * ζ2 * ζb2, 0, 2, 1, 1, 2, 0, 7⟩,
    ⟨(-151/16 : ℂ) * αPow3 * ζb1Pow2 * ζ2 * ζb2, 0, 2, 1, 1, 1, 2, 7⟩,
    ⟨((-17/4 : ℂ) * αPow2 + (11/4 : ℂ) * αPow4) * ζb1Pow2 * ζ2 * ζb2, 0, 2, 1, 1, 1, 1, 7⟩,
    ⟨((-3/4 : ℂ) * α + (3 : ℂ) * αPow3 + (1/2 : ℂ) * αPow5) * ζb1Pow2 * ζ2 * ζb2, 0, 2, 1, 1, 1, 0,
        7⟩,
    ⟨(129/16 : ℂ) * αPow3 * ζb1Pow2 * ζ2 * ζb2, 0, 2, 1, 1, 0, 3, 7⟩,
    ⟨((65/8 : ℂ) * αPow2 + (-45/8 : ℂ) * αPow4) * ζb1Pow2 * ζ2 * ζb2, 0, 2, 1, 1, 0, 2, 7⟩,
    ⟨((-1/4 : ℂ) * α + (-7 : ℂ) * αPow3 + (1/2 : ℂ) * αPow5) * ζb1Pow2 * ζ2 * ζb2, 0, 2, 1, 1, 0,
        1, 7⟩,
    ⟨((-1/2 : ℂ) * αPow2 + (3/2 : ℂ) * αPow4) * ζb1Pow2 * ζ2 * ζb2, 0, 2, 1, 1, 0, 0, 7⟩]

/-- Block 5 of the nonzero-charge Fourier monomials in the `q4112` pair-jet contribution. -/
def p11cPJLCQ4112Block5 (α _ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  let αPow3 : ℂ := α ^ 3
  let ζb1Pow2 : ℂ := ζb1 ^ 2
  let ζb2Pow2 : ℂ := ζb2 ^ 2
  let αPow2 : ℂ := α ^ 2
  let αPow4 : ℂ := α ^ 4
  let ζ2Pow3 : ℂ := ζ2 ^ 3
  let ζb2Pow3 : ℂ := ζb2 ^ 3
  [
    ⟨(-2 : ℂ) * αPow3 * ζb1Pow2 * ζb2Pow2, 0, 2, 0, 2, 3, 0, 7⟩,
    ⟨(3 : ℂ) * αPow3 * ζb1Pow2 * ζb2Pow2, 0, 2, 0, 2, 2, 1, 7⟩,
    ⟨((29/16 : ℂ) * αPow2 + (-47/16 : ℂ) * αPow4) * ζb1Pow2 * ζb2Pow2, 0, 2, 0, 2, 2, 0, 7⟩,
    ⟨(3 : ℂ) * αPow3 * ζb1Pow2 * ζb2Pow2, 0, 2, 0, 2, 1, 2, 7⟩,
    ⟨((-9/8 : ℂ) * αPow2 + (-9/8 : ℂ) * αPow4) * ζb1Pow2 * ζb2Pow2, 0, 2, 0, 2, 1, 1, 7⟩,
    ⟨((-3/8 : ℂ) * α + (2 : ℂ) * αPow3 + (-1/8 : ℂ) * α ^ 5) * ζb1Pow2 * ζb2Pow2, 0, 2, 0, 2, 1, 0,
        7⟩,
    ⟨(-2 : ℂ) * αPow3 * ζb1Pow2 * ζb2Pow2, 0, 2, 0, 2, 0, 3, 7⟩,
    ⟨((-47/16 : ℂ) * αPow2 + (29/16 : ℂ) * αPow4) * ζb1Pow2 * ζb2Pow2, 0, 2, 0, 2, 0, 2, 7⟩,
    ⟨((-1/8 : ℂ) * α + (2 : ℂ) * αPow3 + (-3/8 : ℂ) * α ^ 5) * ζb1Pow2 * ζb2Pow2, 0, 2, 0, 2, 0, 1,
        7⟩,
    ⟨((-1/4 : ℂ) * αPow2 + (-1/4 : ℂ) * αPow4) * ζb1Pow2 * ζb2Pow2, 0, 2, 0, 2, 0, 0, 7⟩,
    ⟨(-1/4 : ℂ) * αPow3 * ζb1 * ζ2Pow3, 0, 1, 3, 0, 3, 0, 7⟩,
    ⟨(7/8 : ℂ) * αPow3 * ζb1 * ζ2Pow3, 0, 1, 3, 0, 2, 1, 7⟩,
    ⟨((-3/4 : ℂ) * αPow2 + (-3/8 : ℂ) * αPow4) * ζb1 * ζ2Pow3, 0, 1, 3, 0, 2, 0, 7⟩,
    ⟨(3/2 : ℂ) * αPow3 * ζb1 * ζ2Pow3, 0, 1, 3, 0, 1, 2, 7⟩,
    ⟨((1/4 : ℂ) * αPow2 + (1 : ℂ) * αPow4) * ζb1 * ζ2Pow3, 0, 1, 3, 0, 1, 1, 7⟩,
    ⟨((-1/2 : ℂ) * α + (-1 : ℂ) * αPow3) * ζb1 * ζ2Pow3, 0, 1, 3, 0, 1, 0, 7⟩,
    ⟨(-45/8 : ℂ) * αPow3 * ζb1 * ζ2Pow3, 0, 1, 3, 0, 0, 3, 7⟩,
    ⟨((6 : ℂ) * αPow2 + (3/8 : ℂ) * αPow4) * ζb1 * ζ2Pow3, 0, 1, 3, 0, 0, 2, 7⟩,
    ⟨((-3/2 : ℂ) * α + (1/2 : ℂ) * αPow3) * ζb1 * ζ2Pow3, 0, 1, 3, 0, 0, 1, 7⟩,
    ⟨(-1/2 : ℂ) * αPow2 * ζb1 * ζ2Pow3, 0, 1, 3, 0, 0, 0, 7⟩,
    ⟨(-5/2 : ℂ) * αPow3 * ζb1 * ζ2 * ζb2Pow2, 0, 1, 1, 2, 3, 0, 7⟩,
    ⟨(-1/8 : ℂ) * αPow3 * ζb1 * ζ2 * ζb2Pow2, 0, 1, 1, 2, 2, 1, 7⟩,
    ⟨((-11/4 : ℂ) * αPow2 + (-13/8 : ℂ) * αPow4) * ζb1 * ζ2 * ζb2Pow2, 0, 1, 1, 2, 2, 0, 7⟩,
    ⟨(33/4 : ℂ) * αPow3 * ζb1 * ζ2 * ζb2Pow2, 0, 1, 1, 2, 1, 2, 7⟩,
    ⟨((43/4 : ℂ) * αPow2 + (-1 : ℂ) * αPow4) * ζb1 * ζ2 * ζb2Pow2, 0, 1, 1, 2, 1, 1, 7⟩,
    ⟨((5/2 : ℂ) * α + (-4 : ℂ) * αPow3) * ζb1 * ζ2 * ζb2Pow2, 0, 1, 1, 2, 1, 0, 7⟩,
    ⟨(-33/8 : ℂ) * αPow3 * ζb1 * ζ2 * ζb2Pow2, 0, 1, 1, 2, 0, 3, 7⟩,
    ⟨((-15/2 : ℂ) * αPow2 + (13/8 : ℂ) * αPow4) * ζb1 * ζ2 * ζb2Pow2, 0, 1, 1, 2, 0, 2, 7⟩,
    ⟨((-9/2 : ℂ) * α + (5/2 : ℂ) * αPow3) * ζb1 * ζ2 * ζb2Pow2, 0, 1, 1, 2, 0, 1, 7⟩,
    ⟨(5/2 : ℂ) * αPow2 * ζb1 * ζ2 * ζb2Pow2, 0, 1, 1, 2, 0, 0, 7⟩,
    ⟨(15/8 : ℂ) * αPow3 * ζb1 * ζb2Pow3, 0, 1, 0, 3, 3, 0, 7⟩,
    ⟨(1/2 : ℂ) * αPow3 * ζb1 * ζb2Pow3, 0, 1, 0, 3, 2, 1, 7⟩,
    ⟨((-2 : ℂ) * αPow2 + (3/8 : ℂ) * αPow4) * ζb1 * ζb2Pow3, 0, 1, 0, 3, 2, 0, 7⟩,
    ⟨(-21/8 : ℂ) * αPow3 * ζb1 * ζb2Pow3, 0, 1, 0, 3, 1, 2, 7⟩,
    ⟨((-11/4 : ℂ) * αPow2 + (1 : ℂ) * αPow4) * ζb1 * ζb2Pow3, 0, 1, 0, 3, 1, 1, 7⟩,
    ⟨((1/2 : ℂ) * α + (1/2 : ℂ) * αPow3) * ζb1 * ζb2Pow3, 0, 1, 0, 3, 1, 0, 7⟩]

/-- Block 6 of the nonzero-charge Fourier monomials in the `q4112` pair-jet contribution. -/
def p11cPJLCQ4112Block6 (α _ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  let αPow3 : ℂ := α ^ 3
  let ζb2Pow3 : ℂ := ζb2 ^ 3
  let αPow2 : ℂ := α ^ 2
  let ζ2Pow4 : ℂ := ζ2 ^ 4
  let ζ2Pow3 : ℂ := ζ2 ^ 3
  [
    ⟨(3/4 : ℂ) * αPow3 * ζb1 * ζb2Pow3, 0, 1, 0, 3, 0, 3, 7⟩,
    ⟨((9/4 : ℂ) * αPow2 + (-3/8 : ℂ) * α ^ 4) * ζb1 * ζb2Pow3, 0, 1, 0, 3, 0, 2, 7⟩,
    ⟨((3/2 : ℂ) * α + (-1 : ℂ) * αPow3) * ζb1 * ζb2Pow3, 0, 1, 0, 3, 0, 1, 7⟩,
    ⟨(-1/2 : ℂ) * αPow2 * ζb1 * ζb2Pow3, 0, 1, 0, 3, 0, 0, 7⟩,
    ⟨(-3/32 : ℂ) * αPow3 * ζ2Pow4, 0, 0, 4, 0, 3, 0, 7⟩,
    ⟨(17/32 : ℂ) * αPow3 * ζ2Pow4, 0, 0, 4, 0, 2, 1, 7⟩,
    ⟨(-7/16 : ℂ) * αPow2 * ζ2Pow4, 0, 0, 4, 0, 2, 0, 7⟩,
    ⟨(-21/32 : ℂ) * αPow3 * ζ2Pow4, 0, 0, 4, 0, 1, 2, 7⟩,
    ⟨(11/8 : ℂ) * αPow2 * ζ2Pow4, 0, 0, 4, 0, 1, 1, 7⟩,
    ⟨(-5/8 : ℂ) * α * ζ2Pow4, 0, 0, 4, 0, 1, 0, 7⟩,
    ⟨(-9/32 : ℂ) * αPow3 * ζ2Pow4, 0, 0, 4, 0, 0, 3, 7⟩,
    ⟨(-3/16 : ℂ) * αPow2 * ζ2Pow4, 0, 0, 4, 0, 0, 2, 7⟩,
    ⟨(5/8 : ℂ) * α * ζ2Pow4, 0, 0, 4, 0, 0, 1, 7⟩,
    ⟨(-1/4 : ℂ) * ζ2Pow4, 0, 0, 4, 0, 0, 0, 7⟩,
    ⟨(11/16 : ℂ) * αPow3 * ζ2Pow3 * ζb2, 0, 0, 3, 1, 3, 0, 7⟩,
    ⟨(-37/16 : ℂ) * αPow3 * ζ2Pow3 * ζb2, 0, 0, 3, 1, 2, 1, 7⟩,
    ⟨(2 : ℂ) * αPow2 * ζ2Pow3 * ζb2, 0, 0, 3, 1, 2, 0, 7⟩,
    ⟨(5/16 : ℂ) * αPow3 * ζ2Pow3 * ζb2, 0, 0, 3, 1, 1, 2, 7⟩,
    ⟨(-7/2 : ℂ) * αPow2 * ζ2Pow3 * ζb2, 0, 0, 3, 1, 1, 1, 7⟩,
    ⟨(7/4 : ℂ) * α * ζ2Pow3 * ζb2, 0, 0, 3, 1, 1, 0, 7⟩,
    ⟨(21/16 : ℂ) * αPow3 * ζ2Pow3 * ζb2, 0, 0, 3, 1, 0, 3, 7⟩,
    ⟨(5/2 : ℂ) * αPow2 * ζ2Pow3 * ζb2, 0, 0, 3, 1, 0, 2, 7⟩,
    ⟨(-15/4 : ℂ) * α * ζ2Pow3 * ζb2, 0, 0, 3, 1, 0, 1, 7⟩,
    ⟨(1 : ℂ) * ζ2Pow3 * ζb2, 0, 0, 3, 1, 0, 0, 7⟩,
    ⟨(21/16 : ℂ) * αPow3 * ζ2 * ζb2Pow3, 0, 0, 1, 3, 3, 0, 7⟩,
    ⟨(5/16 : ℂ) * αPow3 * ζ2 * ζb2Pow3, 0, 0, 1, 3, 2, 1, 7⟩,
    ⟨(5/2 : ℂ) * αPow2 * ζ2 * ζb2Pow3, 0, 0, 1, 3, 2, 0, 7⟩,
    ⟨(-37/16 : ℂ) * αPow3 * ζ2 * ζb2Pow3, 0, 0, 1, 3, 1, 2, 7⟩,
    ⟨(-7/2 : ℂ) * αPow2 * ζ2 * ζb2Pow3, 0, 0, 1, 3, 1, 1, 7⟩,
    ⟨(-15/4 : ℂ) * α * ζ2 * ζb2Pow3, 0, 0, 1, 3, 1, 0, 7⟩,
    ⟨(11/16 : ℂ) * αPow3 * ζ2 * ζb2Pow3, 0, 0, 1, 3, 0, 3, 7⟩,
    ⟨(2 : ℂ) * αPow2 * ζ2 * ζb2Pow3, 0, 0, 1, 3, 0, 2, 7⟩,
    ⟨(7/4 : ℂ) * α * ζ2 * ζb2Pow3, 0, 0, 1, 3, 0, 1, 7⟩,
    ⟨(1 : ℂ) * ζ2 * ζb2Pow3, 0, 0, 1, 3, 0, 0, 7⟩,
    ⟨(-9/32 : ℂ) * αPow3 * ζb2 ^ 4, 0, 0, 0, 4, 3, 0, 7⟩,
    ⟨(-21/32 : ℂ) * αPow3 * ζb2 ^ 4, 0, 0, 0, 4, 2, 1, 7⟩]

/-- Block 7 of the nonzero-charge Fourier monomials in the `q4112` pair-jet contribution. -/
def p11cPJLCQ4112Block7 (α _ζ1 _ζb1 _ζ2 ζb2 : ℂ) : List PJTerm :=
  let αPow2 : ℂ := α ^ 2
  let ζb2Pow4 : ℂ := ζb2 ^ 4
  [
    ⟨(-3/16 : ℂ) * αPow2 * ζb2Pow4, 0, 0, 0, 4, 2, 0, 7⟩,
    ⟨(17/32 : ℂ) * α ^ 3 * ζb2Pow4, 0, 0, 0, 4, 1, 2, 7⟩,
    ⟨(11/8 : ℂ) * αPow2 * ζb2Pow4, 0, 0, 0, 4, 1, 1, 7⟩,
    ⟨(5/8 : ℂ) * α * ζb2Pow4, 0, 0, 0, 4, 1, 0, 7⟩,
    ⟨(-3/32 : ℂ) * α ^ 3 * ζb2Pow4, 0, 0, 0, 4, 0, 3, 7⟩,
    ⟨(-7/16 : ℂ) * αPow2 * ζb2Pow4, 0, 0, 0, 4, 0, 2, 7⟩,
    ⟨(-5/8 : ℂ) * α * ζb2Pow4, 0, 0, 0, 4, 0, 1, 7⟩,
    ⟨(-1/4 : ℂ) * ζb2Pow4, 0, 0, 0, 4, 0, 0, 7⟩]

/-- The nonzero-charge Fourier monomials in the `q4112` pair-jet contribution. -/
def p11cPJLCQ4112 (α ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  p11cPJLCQ4112Block0 α ζ1 ζb1 ζ2 ζb2 ++
    p11cPJLCQ4112Block1 α ζ1 ζb1 ζ2 ζb2 ++
    p11cPJLCQ4112Block2 α ζ1 ζb1 ζ2 ζb2 ++
    p11cPJLCQ4112Block3 α ζ1 ζb1 ζ2 ζb2 ++
    p11cPJLCQ4112Block4 α ζ1 ζb1 ζ2 ζb2 ++
    p11cPJLCQ4112Block5 α ζ1 ζb1 ζ2 ζb2 ++
    p11cPJLCQ4112Block6 α ζ1 ζb1 ζ2 ζb2 ++
    p11cPJLCQ4112Block7 α ζ1 ζb1 ζ2 ζb2

/-- Coefficient after angle averaging for quartic monomial 0 in the `q4112` pair-jet
  contribution. -/
def p11cPJCQ4112Block0 (a : ℝ) : ℝ :=
  ((5/2 : ℝ) + (25/4 : ℝ) * a ^ 2) * p11cLaplace (7/2 : ℝ) 0 a +
        ((-4 : ℝ) * a + (17/4 : ℝ) * a ^ 3) * p11cLaplace (7/2 : ℝ) 1 a +
        ((-23/4 : ℝ) * a ^ 2) * p11cLaplace (7/2 : ℝ) 2 a +
        ((-13/4 : ℝ) * a ^ 3) * p11cLaplace (7/2 : ℝ) 3 a

/-- Coefficient after angle averaging for quartic monomial 1 in the `q4112` pair-jet
  contribution. -/
def p11cPJCQ4112Block1 (a : ℝ) : ℝ :=
  ((-15/2 : ℝ) * a + (-109/8 : ℝ) * a ^ 3) * p11cLaplace (7/2 : ℝ) 0 a +
        ((17/2 : ℝ) * a ^ 2 + (-21/8 : ℝ) * a ^ 4) * p11cLaplace (7/2 : ℝ) 1 a +
        ((3/2 : ℝ) * a + (33/4 : ℝ) * a ^ 3) * p11cLaplace (7/2 : ℝ) 2 a +
        ((5/2 : ℝ) * a ^ 2 + (13/8 : ℝ) * a ^ 4) * p11cLaplace (7/2 : ℝ) 3 a +
        ((11/8 : ℝ) * a ^ 3) * p11cLaplace (7/2 : ℝ) 4 a

/-- Coefficient after angle averaging for quartic monomial 2 in the `q4112` pair-jet
  contribution. -/
def p11cPJCQ4112Block2 (a : ℝ) : ℝ :=
  ((105/16 : ℝ) * a ^ 2 + (105/16 : ℝ) * a ^ 4) * p11cLaplace (7/2 : ℝ) 0 a +
        ((-1/8 : ℝ) * a + (-75/8 : ℝ) * a ^ 3 + (-1/8 : ℝ) * a ^ 5) * p11cLaplace (7/2 : ℝ) 1 a +
        ((-3/8 : ℝ) * a ^ 2 + (-3/8 : ℝ) * a ^ 4) * p11cLaplace (7/2 : ℝ) 2 a +
        ((-3/8 : ℝ) * a + (-5/16 : ℝ) * a ^ 3 + (-3/8 : ℝ) * a ^ 5) * p11cLaplace (7/2 : ℝ) 3 a +
        ((-11/16 : ℝ) * a ^ 2 + (-11/16 : ℝ) * a ^ 4) * p11cLaplace (7/2 : ℝ) 4 a +
        ((-5/16 : ℝ) * a ^ 3) * p11cLaplace (7/2 : ℝ) 5 a

/-- Coefficient after angle averaging for quartic monomial 3 in the `q4112` pair-jet
  contribution. -/
def p11cPJCQ4112Block3 (a : ℝ) : ℝ :=
  ((-15/2 : ℝ) * a + (-109/8 : ℝ) * a ^ 3) * p11cLaplace (7/2 : ℝ) 0 a +
        ((17/2 : ℝ) * a ^ 2 + (-21/8 : ℝ) * a ^ 4) * p11cLaplace (7/2 : ℝ) 1 a +
        ((3/2 : ℝ) * a + (33/4 : ℝ) * a ^ 3) * p11cLaplace (7/2 : ℝ) 2 a +
        ((5/2 : ℝ) * a ^ 2 + (13/8 : ℝ) * a ^ 4) * p11cLaplace (7/2 : ℝ) 3 a +
        ((11/8 : ℝ) * a ^ 3) * p11cLaplace (7/2 : ℝ) 4 a

/-- Coefficient after angle averaging for quartic monomial 4 in the `q4112` pair-jet
  contribution. -/
def p11cPJCQ4112Block4 (a : ℝ) : ℝ :=
  ((37/2 : ℝ) * a ^ 2 + (37/2 : ℝ) * a ^ 4) * p11cLaplace (7/2 : ℝ) 0 a +
        ((2 : ℝ) * a + (-4 : ℝ) * a ^ 3 + (2 : ℝ) * a ^ 5) * p11cLaplace (7/2 : ℝ) 1 a +
        ((-25/2 : ℝ) * a ^ 2 + (-25/2 : ℝ) * a ^ 4) * p11cLaplace (7/2 : ℝ) 2 a +
        ((-12 : ℝ) * a ^ 3) * p11cLaplace (7/2 : ℝ) 3 a

/-- Coefficient after angle averaging for quartic monomial 5 in the `q4112` pair-jet
  contribution. -/
def p11cPJCQ4112Block5 (a : ℝ) : ℝ :=
  ((-109/8 : ℝ) * a ^ 3 + (-15/2 : ℝ) * a ^ 5) * p11cLaplace (7/2 : ℝ) 0 a +
        ((-21/8 : ℝ) * a ^ 2 + (17/2 : ℝ) * a ^ 4) * p11cLaplace (7/2 : ℝ) 1 a +
        ((33/4 : ℝ) * a ^ 3 + (3/2 : ℝ) * a ^ 5) * p11cLaplace (7/2 : ℝ) 2 a +
        ((13/8 : ℝ) * a ^ 2 + (5/2 : ℝ) * a ^ 4) * p11cLaplace (7/2 : ℝ) 3 a +
        ((11/8 : ℝ) * a ^ 3) * p11cLaplace (7/2 : ℝ) 4 a

/-- Coefficient after angle averaging for quartic monomial 6 in the `q4112` pair-jet
  contribution. -/
def p11cPJCQ4112Block6 (a : ℝ) : ℝ :=
  ((105/16 : ℝ) * a ^ 2 + (105/16 : ℝ) * a ^ 4) * p11cLaplace (7/2 : ℝ) 0 a +
        ((-1/8 : ℝ) * a + (-75/8 : ℝ) * a ^ 3 + (-1/8 : ℝ) * a ^ 5) * p11cLaplace (7/2 : ℝ) 1 a +
        ((-3/8 : ℝ) * a ^ 2 + (-3/8 : ℝ) * a ^ 4) * p11cLaplace (7/2 : ℝ) 2 a +
        ((-3/8 : ℝ) * a + (-5/16 : ℝ) * a ^ 3 + (-3/8 : ℝ) * a ^ 5) * p11cLaplace (7/2 : ℝ) 3 a +
        ((-11/16 : ℝ) * a ^ 2 + (-11/16 : ℝ) * a ^ 4) * p11cLaplace (7/2 : ℝ) 4 a +
        ((-5/16 : ℝ) * a ^ 3) * p11cLaplace (7/2 : ℝ) 5 a

/-- Coefficient after angle averaging for quartic monomial 7 in the `q4112` pair-jet
  contribution. -/
def p11cPJCQ4112Block7 (a : ℝ) : ℝ :=
  ((-109/8 : ℝ) * a ^ 3 + (-15/2 : ℝ) * a ^ 5) * p11cLaplace (7/2 : ℝ) 0 a +
        ((-21/8 : ℝ) * a ^ 2 + (17/2 : ℝ) * a ^ 4) * p11cLaplace (7/2 : ℝ) 1 a +
        ((33/4 : ℝ) * a ^ 3 + (3/2 : ℝ) * a ^ 5) * p11cLaplace (7/2 : ℝ) 2 a +
        ((13/8 : ℝ) * a ^ 2 + (5/2 : ℝ) * a ^ 4) * p11cLaplace (7/2 : ℝ) 3 a +
        ((11/8 : ℝ) * a ^ 3) * p11cLaplace (7/2 : ℝ) 4 a

/-- Coefficient after angle averaging for quartic monomial 8 in the `q4112` pair-jet
  contribution. -/
def p11cPJCQ4112Block8 (a : ℝ) : ℝ :=
  ((25/4 : ℝ) * a ^ 4 + (5/2 : ℝ) * a ^ 6) * p11cLaplace (7/2 : ℝ) 0 a +
        ((17/4 : ℝ) * a ^ 3 + (-4 : ℝ) * a ^ 5) * p11cLaplace (7/2 : ℝ) 1 a +
        ((-23/4 : ℝ) * a ^ 4) * p11cLaplace (7/2 : ℝ) 2 a +
        ((-13/4 : ℝ) * a ^ 3) * p11cLaplace (7/2 : ℝ) 3 a

theorem p11cPJLN_q4112_0_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLNQ4112Block0 α ζ1 ζb1 ζ2 ζb2,
    t.charge = 0 := by
  unfold p11cPJLNQ4112Block0
  simp [PJTerm.charge]

theorem p11cPJLN_q4112_1_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLNQ4112Block1 α ζ1 ζb1 ζ2 ζb2,
    t.charge = 0 := by
  unfold p11cPJLNQ4112Block1
  simp [PJTerm.charge]

theorem p11cPJLN_q4112_2_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLNQ4112Block2 α ζ1 ζb1 ζ2 ζb2,
    t.charge = 0 := by
  unfold p11cPJLNQ4112Block2
  simp [PJTerm.charge]

theorem p11cPJLC_q4112_0_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLCQ4112Block0 α ζ1 ζb1 ζ2 ζb2,
    t.charge ≠ 0 := by
  unfold p11cPJLCQ4112Block0
  simp [PJTerm.charge]

theorem p11cPJLC_q4112_1_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLCQ4112Block1 α ζ1 ζb1 ζ2 ζb2,
    t.charge ≠ 0 := by
  unfold p11cPJLCQ4112Block1
  simp [PJTerm.charge]

theorem p11cPJLC_q4112_2_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLCQ4112Block2 α ζ1 ζb1 ζ2 ζb2,
    t.charge ≠ 0 := by
  unfold p11cPJLCQ4112Block2
  simp [PJTerm.charge]

theorem p11cPJLC_q4112_3_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLCQ4112Block3 α ζ1 ζb1 ζ2 ζb2,
    t.charge ≠ 0 := by
  unfold p11cPJLCQ4112Block3
  simp [PJTerm.charge]

theorem p11cPJLC_q4112_4_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLCQ4112Block4 α ζ1 ζb1 ζ2 ζb2,
    t.charge ≠ 0 := by
  unfold p11cPJLCQ4112Block4
  simp [PJTerm.charge]

theorem p11cPJLC_q4112_5_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLCQ4112Block5 α ζ1 ζb1 ζ2 ζb2,
    t.charge ≠ 0 := by
  unfold p11cPJLCQ4112Block5
  simp [PJTerm.charge]

theorem p11cPJLC_q4112_6_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLCQ4112Block6 α ζ1 ζb1 ζ2 ζb2,
    t.charge ≠ 0 := by
  unfold p11cPJLCQ4112Block6
  simp [PJTerm.charge]

theorem p11cPJLC_q4112_7_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLCQ4112Block7 α ζ1 ζb1 ζ2 ζb2,
    t.charge ≠ 0 := by
  unfold p11cPJLCQ4112Block7
  simp [PJTerm.charge]

theorem p11cPJ_q4112_neutral (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLNQ4112 α ζ1 ζb1 ζ2 ζb2, t.charge
    = 0 := by
  unfold p11cPJLNQ4112
  simp only [List.forall_mem_append]
  exact ⟨⟨p11cPJLN_q4112_0_ok _ _ _ _ _, p11cPJLN_q4112_1_ok _ _ _ _ _⟩, p11cPJLN_q4112_2_ok _ _ _
      _ _⟩

theorem p11cPJ_q4112_charged (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLCQ4112 α ζ1 ζb1 ζ2 ζb2, t.charge
    ≠ 0 := by
  unfold p11cPJLCQ4112
  simp only [List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨p11cPJLC_q4112_0_ok _ _ _ _ _, p11cPJLC_q4112_1_ok _ _ _ _ _⟩, p11cPJLC_q4112_2_ok _
      _ _ _ _⟩, p11cPJLC_q4112_3_ok _ _ _ _ _⟩, p11cPJLC_q4112_4_ok _ _ _ _ _⟩, p11cPJLC_q4112_5_ok
      _ _ _ _ _⟩, p11cPJLC_q4112_6_ok _ _ _ _ _⟩, p11cPJLC_q4112_7_ok _ _ _ _ _⟩

theorem p11cPJ_q4112_eq (α ζ1 ζb1 ζ2 ζb2 Em0 Ep0 Em1 Ep1 S : ℂ) :
    p11cPJq4112 α (ζ1 * Em0) (ζb1 * Ep0) (ζ2 * Em1) (ζb2 * Ep1) (Ep0 * Em1) (Em0 * Ep1) S =
      p11cPJsum (p11cPJLNQ4112 α ζ1 ζb1 ζ2 ζb2) Em0 Ep0 Em1 Ep1 S +
        p11cPJsum (p11cPJLCQ4112 α ζ1 ζb1 ζ2 ζb2) Em0 Ep0 Em1 Ep1 S := by
  simp only [p11cPJq4112, p11cPJLNQ4112, p11cPJLCQ4112, p11cPJLNQ4112Block0, p11cPJLNQ4112Block1,
      p11cPJLNQ4112Block2, p11cPJLCQ4112Block0, p11cPJLCQ4112Block1, p11cPJLCQ4112Block2,
        p11cPJLCQ4112Block3,
      p11cPJLCQ4112Block4, p11cPJLCQ4112Block5, p11cPJLCQ4112Block6, p11cPJLCQ4112Block7,
        p11cPJN, p11cPJv,
      p11cPJj1, p11cPJj2, p11cPJj3, p11cPJj4, Jet5.add, Jet5.mul, Jet5.smul, Jet5.neg, p11cPJsum,
      p11cPJKa, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  ring

theorem p11cPJ_q4112_avg {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (ζ1 ζb1 ζ2 ζb2 : ℂ) :
    ∫ l in Set.pi univ (fun _ : Fin 2 => Icc (0 : ℝ) (2 * π)),
        p11cPJq4112 (a : ℂ) (ζ1 * p11cPJE (-1) (l 0)) (ζb1 * p11cPJE 1 (l 0))
          (ζ2 * p11cPJE (-1) (l 1)) (ζb2 * p11cPJE 1 (l 1))
          (p11cPJE 1 (l 0) * p11cPJE (-1) (l 1)) (p11cPJE (-1) (l 0) * p11cPJE 1 (l 1))
          ((p11cPJS a (l 0 - l 1) : ℝ) : ℂ) =
      ((2 * π : ℝ) : ℂ) * ((2 * π : ℝ) : ℂ) * (
      ζ2 ^ 2 * ζb2 ^ 2 * ((p11cPJCQ4112Block0 a : ℝ) : ℂ) +
      ζb1 * ζ2 ^ 2 * ζb2 * ((p11cPJCQ4112Block1 a : ℝ) : ℂ) +
      ζb1 ^ 2 * ζ2 ^ 2 * ((p11cPJCQ4112Block2 a : ℝ) : ℂ) +
      ζ1 * ζ2 * ζb2 ^ 2 * ((p11cPJCQ4112Block3 a : ℝ) : ℂ) +
      ζ1 * ζb1 * ζ2 * ζb2 * ((p11cPJCQ4112Block4 a : ℝ) : ℂ) +
      ζ1 * ζb1 ^ 2 * ζ2 * ((p11cPJCQ4112Block5 a : ℝ) : ℂ) +
      ζ1 ^ 2 * ζb2 ^ 2 * ((p11cPJCQ4112Block6 a : ℝ) : ℂ) +
      ζ1 ^ 2 * ζb1 * ζb2 * ((p11cPJCQ4112Block7 a : ℝ) : ℂ) +
      ζ1 ^ 2 * ζb1 ^ 2 * ((p11cPJCQ4112Block8 a : ℝ) : ℂ)) := by
  have h : ∀ l : Fin 2 → ℝ,
      p11cPJq4112 (a : ℂ) (ζ1 * p11cPJE (-1) (l 0)) (ζb1 * p11cPJE 1 (l 0))
          (ζ2 * p11cPJE (-1) (l 1)) (ζb2 * p11cPJE 1 (l 1))
          (p11cPJE 1 (l 0) * p11cPJE (-1) (l 1)) (p11cPJE (-1) (l 0) * p11cPJE 1 (l 1))
          ((p11cPJS a (l 0 - l 1) : ℝ) : ℂ) =
        p11cPJat a (p11cPJLNQ4112 (a : ℂ) ζ1 ζb1 ζ2 ζb2) l +
          p11cPJat a (p11cPJLCQ4112 (a : ℂ) ζ1 ζb1 ζ2 ζb2) l := fun l =>
    p11cPJ_q4112_eq _ _ _ _ _ _ _ _ _ _
  simp_rw [h]
  rw [integral_add (p11cPJat_integrableOn ha _) (p11cPJat_integrableOn ha _),
    p11cPJ_sum_integral_charged ha _ (p11cPJ_q4112_charged _ _ _ _ _),
    p11cPJ_sum_integral_neutral ha _ (p11cPJ_q4112_neutral _ _ _ _ _), add_zero]
  simp only [p11cPJLNQ4112, p11cPJLNQ4112Block0, p11cPJLNQ4112Block1, p11cPJLNQ4112Block2,
    p11cPJCQ4112Block0,
      p11cPJCQ4112Block1, p11cPJCQ4112Block2, p11cPJCQ4112Block3, p11cPJCQ4112Block4,
        p11cPJCQ4112Block5,
      p11cPJCQ4112Block6, p11cPJCQ4112Block7, p11cPJCQ4112Block8, List.map_append, List.sum_append,
      List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PJTerm.fourierIdx]
  norm_num [p11cPJ_laplace_neg]
  ring

theorem p11cPJ_q4112_integrable {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (ζ1 ζb1 ζ2 ζb2 : ℂ) :
    IntegrableOn (fun l : Fin 2 → ℝ =>
        p11cPJq4112 (a : ℂ) (ζ1 * p11cPJE (-1) (l 0)) (ζb1 * p11cPJE 1 (l 0))
          (ζ2 * p11cPJE (-1) (l 1)) (ζb2 * p11cPJE 1 (l 1))
          (p11cPJE 1 (l 0) * p11cPJE (-1) (l 1)) (p11cPJE (-1) (l 0) * p11cPJE 1 (l 1))
          ((p11cPJS a (l 0 - l 1) : ℝ) : ℂ))
      (Set.pi univ (fun _ : Fin 2 => Icc (0 : ℝ) (2 * π))) volume := by
  have h : ∀ l : Fin 2 → ℝ,
      p11cPJq4112 (a : ℂ) (ζ1 * p11cPJE (-1) (l 0)) (ζb1 * p11cPJE 1 (l 0))
          (ζ2 * p11cPJE (-1) (l 1)) (ζb2 * p11cPJE 1 (l 1))
          (p11cPJE 1 (l 0) * p11cPJE (-1) (l 1)) (p11cPJE (-1) (l 0) * p11cPJE 1 (l 1))
          ((p11cPJS a (l 0 - l 1) : ℝ) : ℂ) =
        p11cPJat a (p11cPJLNQ4112 (a : ℂ) ζ1 ζb1 ζ2 ζb2) l +
          p11cPJat a (p11cPJLCQ4112 (a : ℂ) ζ1 ζb1 ζ2 ζb2) l := fun l =>
    p11cPJ_q4112_eq _ _ _ _ _ _ _ _ _ _
  simp_rw [h]
  exact (p11cPJat_integrableOn ha _).add (p11cPJat_integrableOn ha _)


end KAM.Planetary

end
