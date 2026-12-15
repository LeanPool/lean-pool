/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Check4Fast

/-! # Check 4 replay with precomputed line profiles -/

@[expose] public section

namespace YuHalf.Cert.Check4Fast

open YuHalf.Cert.Check4Eval

/-- Profile data for a single endpoint of the line interpolation. -/
structure LineProfile where
  /-- The line value at the center of the interval. -/
  center : B
  /-- The slope of the interpolated line. -/
  slope : B
  /-- The profile value and derivative at the center plus half the line value. -/
  plusProfile : B × B
  /-- The profile value and derivative at the center minus half the line value. -/
  minusProfile : B × B
  /-- The square of one plus half the line slope. -/
  plusScaleSq : B
  /-- The square of one minus half the line slope. -/
  minusScaleSq : B
  /-- The derivative at the plus sample, scaled by one plus half the line slope. -/
  plusSlope : B
  /-- The derivative at the minus sample, scaled by one minus half the line slope. -/
  minusSlope : B
  /-- The second derivative enclosure over the interval of plus samples. -/
  plusSecond : B
  /-- The second derivative enclosure over the interval of minus samples. -/
  minusSecond : B
  deriving DecidableEq

/-- Compute the profile values, slopes, and curvature bounds for one line. -/
def profileAtLine (cA cB cM slope intercept : B) : LineProfile :=
  let center := addS (mulS slope cM) intercept
  let halfCenter := divS center twoS
  let plusProfile := fastSValDerivPtTab (addS cM halfCenter)
  let minusProfile := fastSValDerivPtTab (subS cM halfCenter)
  let halfSlope := divS slope twoS
  let plusScale := addS oneS halfSlope
  let minusScale := subS oneS halfSlope
  let xHigh := divS (addS (mulS slope cB) intercept) twoS
  let xLow := divS (addS (mulS slope cA) intercept) twoS
  let minusLow := subS cA xLow
  let minusHigh := subS cB xHigh
  ⟨center, slope, plusProfile, minusProfile, sqS plusScale, sqS minusScale,
    mulS plusScale plusProfile.2, mulS minusScale minusProfile.2,
    fastSD2EnclTab (addS cA xLow) (addS cB xHigh),
    fastSD2EnclTab (minS minusLow minusHigh) (maxS minusLow minusHigh)⟩

/-- Test the line's lower bounds using its static profile and the leaf coefficients. -/
def lineFromProfile (line : LineProfile) (hC scM sdcM d2C aLo bLo aHi bHi c0 : B) : Bool :=
  let c0xM := mulS c0 line.center
  let hMLo :=
    subS (addS (addS (mulS aLo line.plusProfile.1) (mulS bLo line.minusProfile.1)) c0xM) scM
  let hMHi :=
    subS (addS (addS (mulS aHi line.plusProfile.1) (mulS bHi line.minusProfile.1)) c0xM) scM
  band (band (posS hMLo) (posS hMHi))
    (bind4B (hlineD2Stage hC d2C aLo bLo aHi bHi hMLo hMHi line.plusScaleSq line.minusScaleSq)
      (subS
        (addS (addS (mulS aLo line.plusSlope) (mulS bLo line.minusSlope)) (mulS c0 line.slope))
        sdcM)
      (subS
        (addS (addS (mulS aHi line.plusSlope) (mulS bHi line.minusSlope)) (mulS c0 line.slope))
        sdcM)
      line.plusSecond line.minusSecond)

theorem lineFromProfile_eq (cA cB cM hC scM sdcM d2C al be aLo bLo aHi bHi c0 : B) :
    lineFromProfile (profileAtLine cA cB cM al be) hC scM sdcM d2C aLo bLo aHi bHi c0 =
      evalHLinePairPosFast cA cB cM hC scM sdcM d2C al be aLo bLo aHi bHi c0 := by
  delta lineFromProfile profileAtLine evalHLinePairPosFast hlineXMStage hlineHalfXMStage
    hlineSumStage
    hlinePairsStage hlineC0XMStage hlineHMStage hlineXEndStage hlineSpSmStage hlineDerivStage
  simp only [stepB_eq, stepPairB_eq, bind2B_eq, bind4B_eq, bind5B_eq]

/-- Form the sample line at this interpolation endpoint. -/
def prepareLine (cA cB cM atSlope btInt xBot theta : B) : LineProfile :=
  profileAtLine cA cB cM (mulS theta atSlope)
    (addS (mulS xBot (subS oneS theta)) (mulS theta btInt))

/-- Verify both sampled lines using the coefficients for the same leaf. -/
def evaluateLeafLines (hC scM sdcM d2C : B) (left right : LineProfile)
    (aLo bLo aHi bHi c0 : B) : Bool :=
  band (lineFromProfile left hC scM sdcM d2C aLo bLo aHi bHi c0)
    (lineFromProfile right hC scM sdcM d2C aLo bLo aHi bHi c0)

/-- Check the sign prerequisites, then form the coefficients of the sampled lines. -/
def preparedPosStage (shLo shHi al omAl hC scM sdcM d2C : B) (left right : LineProfile)
    (c01 c02 d1 d2 c1Hi1 c1Hi2 c2Lo1 c2Lo2 : B) : Bool :=
  band (band (band (posS c1Hi1) (posS c1Hi2)) (band (posS c2Lo1) (posS c2Lo2)))
    (bind5B (evaluateLeafLines hC scM sdcM d2C left right)
      (sqrtS (mulS (subS (subS halfS (mulS al d1)) (mulS shLo c01)) c2Lo2))
      (sqrtS (mulS c2Lo1 (subS (subS halfS (mulS al d2)) (mulS shLo c02))))
      (sqrtS (mulS c1Hi1 (addS (subS halfS (mulS omAl d2)) (mulS shHi c02))))
      (sqrtS (mulS (addS (subS halfS (mulS omAl d1)) (mulS shHi c01)) c1Hi2))
      (sqrtS (mulS c01 c02)))

/-- Enclose the four quantities entering the positivity stage. -/
def preparedDCStage (shLo shHi al omAl hC scM sdcM d2C : B) (left right : LineProfile)
    (c01 c02 d1 d2 : B) : Bool :=
  bind4B (preparedPosStage shLo shHi al omAl hC scM sdcM d2C left right c01 c02 d1 d2)
    (subS (subS halfS (mulS al d1)) (mulS shHi c01))
    (subS (subS halfS (mulS al d2)) (mulS shHi c02))
    (addS (subS halfS (mulS omAl d1)) (mulS shLo c01))
    (addS (subS halfS (mulS omAl d2)) (mulS shLo c02))

/-- Check the witness coordinates before evaluating the coefficient bounds. -/
def preparedUStage (rml shLo shHi al omAl twoLam hC scM sdcM d2C : B)
    (left right : LineProfile) (u1 u2 : B) : Bool :=
  band (band (band (posS u1) (ltS u1 oneS)) (band (posS u2) (ltS u2 oneS)))
    (bind4B (preparedDCStage shLo shHi al omAl hC scM sdcM d2C left right)
      (mulS rml u1) (mulS rml u2)
      (divS (subS oneS (sqrtS (subS oneS (sqS u1)))) twoLam)
      (divS (subS oneS (sqrtS (subS oneS (sqS u2)))) twoLam))

/-- Evaluate the leaf with precomputed profiles for both sampled lines. -/
def preparedLeaf (p : Fn4Params) (hC : B) (scPair : B × B) (d2C : B)
    (left right : LineProfile) (u1 u2 : Nat) : Bool :=
  bind2B
    (preparedUStage p.rml p.shLo p.shHi p.al p.omAl p.twoLam hC scPair.1 scPair.2 d2C left right)
    (normB (uOfNat32 u1)) (normB (uOfNat32 u2))

theorem preparedLeaf_eq (p : Fn4Params) (cA cB cM hC : B) (scPair : B × B)
    (d2C thetaA thetaB : B) (u1 u2 : Nat) :
    preparedLeaf p hC scPair d2C
      (prepareLine cA cB cM p.atSlope p.btInt p.xBot thetaA)
      (prepareLine cA cB cM p.atSlope p.btInt p.xBot thetaB) u1 u2 =
    checkC4LeafFast p.rml p.shLo p.shHi p.al p.omAl p.twoLam p.atSlope p.btInt p.xBot
      cA cB cM hC scPair d2C thetaA thetaB u1 u2 := by
  delta preparedLeaf preparedUStage preparedDCStage preparedPosStage evaluateLeafLines prepareLine
    checkC4LeafFast leafUStage leafDCStage leafPosStage leafCoeffsStage leafCallLine
  simp only [bind2B_eq, bind4B_eq, bind5B_eq, lineFromProfile_eq]

/-- Retrieve the static profile at a specified line and prepared center. -/
abbrev LineLookup := B → B → B → B → LineProfile

/-- The line lookup expected for a given set of strip parameters. -/
def defaultLineLookup (p : Fn4Params) : LineLookup :=
  fun cA cB cM theta => prepareLine cA cB cM p.atSlope p.btInt p.xBot theta

/-- Apply the static profiles of the two lines to a leaf's dynamic data. -/
def lookupLeaf (p : Fn4Params) (lookup : LineLookup) (cA cB cM hC : B)
    (scPair : B × B) (d2C thA thB : B) (u1N u2N : Nat) : Bool :=
  preparedLeaf p hC scPair d2C (lookup cA cB cM thA) (lookup cA cB cM thB) u1N u2N

theorem lookupLeaf_eq (p : Fn4Params) (lookup : LineLookup)
    (lookup_eq : lookup = defaultLineLookup p) (cA cB cM hC : B)
    (scPair : B × B) (d2C thA thB : B) (u1N u2N : Nat) :
    lookupLeaf p lookup cA cB cM hC scPair d2C thA thB u1N u2N =
      checkC4LeafFast p.rml p.shLo p.shHi p.al p.omAl p.twoLam p.atSlope p.btInt p.xBot
        cA cB cM hC scPair d2C thA thB u1N u2N := by
  subst lookup
  exact preparedLeaf_eq p cA cB cM hC scPair d2C thA thB u1N u2N

/-- Prepare the center data on reaching a leaf without hoisted interval data. -/
def lookupLeafWithCenter (p : Fn4Params) (lookup : LineLookup)
    (cA cB thA thB : B) (u1N u2N : Nat) (cM : B) : Bool :=
  bind2B
    (stepPairB (finish p lookup cA cB thA thB u1N u2N cM) (fastSValDerivPtTab cM))
    (maxS (subS cB cM) (subS cM cA))
    (fastSD2EnclTab cA cB)
where
  /-- Evaluate a leaf using its now-computed interval data. -/
  finish (p : Fn4Params) (lookup : LineLookup) (cA cB thA thB : B)
      (u1N u2N : Nat) (cM : B) (scPair : B × B) (hC d2C : B) : Bool :=
    lookupLeaf p lookup cA cB cM hC scPair d2C thA thB u1N u2N

theorem lookupLeafWithCenter_eq (p : Fn4Params) (lookup : LineLookup)
    (lookup_eq : lookup = defaultLineLookup p) (cA cB thA thB : B)
    (u1N u2N : Nat) (cM : B) :
    lookupLeafWithCenter p lookup cA cB thA thB u1N u2N cM =
      leafFastWithCM p.rml p.shLo p.shHi p.al p.omAl p.twoLam p.atSlope p.btInt p.xBot
        cA cB thA thB u1N u2N cM := by
  unfold lookupLeafWithCenter leafFastWithCM lookupLeafWithCenter.finish
    leafFastWithCM.leafFastFinish
  simp only [stepPairB_eq, bind2B_eq, lookupLeaf_eq p lookup lookup_eq]

/-- Traverse the same tree using static profile lookups in the leaf tests. -/
def evalC4GoWithLookup (p : Fn4Params) (lookup : LineLookup) :
    C4Tree → C4Continuation
  | .spC l r, _, cA, cB, _, _, _, _, thA, thB =>
    stepB (spCCont (evalC4GoWithLookup p lookup l) (evalC4GoWithLookup p lookup r)
      cA cB thA thB) (midPtS cA cB)
  | .spT l r, false, cA, cB, _, _, _, _, thA, thB =>
    stepB (spTInitCM (evalC4GoWithLookup p lookup l) (evalC4GoWithLookup p lookup r)
      cA cB thA thB) (midPtS cA cB)
  | .spT l r, true, cA, cB, cM, hC, scPair, d2C, thA, thB =>
    stepB (spTWithThM (evalC4GoWithLookup p lookup l) (evalC4GoWithLookup p lookup r)
      cA cB cM hC scPair d2C thA thB) (midPtS thA thB)
  | .lf u1N u2N, false, cA, cB, _, _, _, _, thA, thB =>
    stepB (lookupLeafWithCenter p lookup cA cB thA thB u1N u2N) (midPtS cA cB)
  | .lf u1N u2N, true, cA, cB, cM, hC, scPair, d2C, thA, thB =>
    lookupLeaf p lookup cA cB cM hC scPair d2C thA thB u1N u2N

theorem evalC4GoWithLookup_eq (p : Fn4Params) (lookup : LineLookup)
    (lookup_eq : lookup = defaultLineLookup p) (t : C4Tree) :
    evalC4GoWithLookup p lookup t =
      evalC4Go p.rml p.shLo p.shHi p.al p.omAl p.twoLam p.atSlope p.btInt p.xBot t := by
  funext hoisted cA cB cM hC scPair d2C thA thB
  induction t generalizing hoisted cA cB cM hC scPair d2C thA thB with
  | lf u1N u2N =>
    cases hoisted <;> simp only [evalC4GoWithLookup, evalC4Go, leafFast, stepB_eq,
      lookupLeafWithCenter_eq p lookup lookup_eq, lookupLeaf_eq p lookup lookup_eq]
  | spC l r ihL ihR =>
    simp only [evalC4GoWithLookup, evalC4Go, stepB_eq, spCCont, ihL, ihR]
  | spT l r ihL ihR =>
    cases hoisted <;> simp only [evalC4GoWithLookup, evalC4Go, stepB_eq, spTWithThM,
      spTInitCM, spTInitFinish, stepPairB_eq, bind2B_eq, ihL, ihR]

/-- Replay with the supplied static line lookups for the selected strip. -/
def evalC4TreeWithLookup (p : Fn4Params) (lookup : LineLookup)
    (cA cB thA thB : B) (t : C4Tree) : Bool :=
  evalC4GoWithLookup p lookup t false cA cB cA cA (cA, cA) cA thA thB

theorem evalC4TreeWithLookup_eq (p : Fn4Params) (lookup : LineLookup)
    (lookup_eq : lookup = defaultLineLookup p) (cA cB thA thB : B) (t : C4Tree) :
    evalC4TreeWithLookup p lookup cA cB thA thB t = evalC4TreePre p cA cB thA thB t := by
  unfold evalC4TreeWithLookup evalC4TreePre
  rw [evalC4GoWithLookup_eq p lookup lookup_eq]

end YuHalf.Cert.Check4Fast
