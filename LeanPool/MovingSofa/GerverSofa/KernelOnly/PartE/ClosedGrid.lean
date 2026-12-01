/-
Copyright (c) 2026 Dawid Trela and OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dawid Trela, OpenAI
-/
module

public import LeanPool.MovingSofa.Development.Geometry.Foundations.AreaCertificateInputs

/-!
# Closed binary-grid replay for the Gerver certificates

The integer calculations can be checked while the geometric foundations build.
The soundness proofs in `FixedPointResiduals` connect the grid results to the
rational interval checker.
-/

@[expose] public section

namespace GerverSofa.PartE.FixedPointResiduals.BinaryGrid

open MovingSofa.GerverAreaCert

/-- One grid unit is 2⁻³⁰, so most endpoint products fit in small integers. -/
def denominator : ℤ := 1073741824

namespace ShiftedGrid

/-- Test whether an integer is nonnegative by inspecting its constructor. -/
def nonnegative : Int → Bool
  | .ofNat _ => true
  | .negSucc _ => false

/-- Test strict positivity without subtracting the two sides of a comparison. -/
def positive : Int → Bool
  | .ofNat n => n != 0
  | .negSucc _ => false

/-- Compare signed endpoints by comparing their natural magnitudes. -/
def endpointLE : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.ble a b
  | .negSucc a, .negSucc b => Nat.ble b a
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false

/-- Select the lower of two endpoints for a product enclosure. -/
def lowerEndpoint (a b : ℤ) : ℤ := bif endpointLE a b then a else b

/-- Select the higher of two endpoints for a product enclosure. -/
def upperEndpoint (a b : ℤ) : ℤ := bif endpointLE a b then b else a

/-- Round a product down at its lower endpoint and up at its upper endpoint. -/
def round (lo hi : ℤ) : SI := ⟨lo >>> (30 : Nat), -((-hi) >>> (30 : Nat))⟩

/-- Multiply on the binary grid when the right interval is nonnegative. -/
def mulRight (left right : SI) : SI :=
  round
    (left.lo * (bif nonnegative left.lo then right.lo else right.hi))
    (left.hi * (bif nonnegative left.hi then right.hi else right.lo))

/-- Multiply on the binary grid with shifts for outward rounding. -/
def mul (left right : SI) : SI :=
  bif nonnegative right.lo then mulRight left right
  else bif nonnegative left.lo then mulRight right left
  else
    let ll := left.lo * right.lo
    let lh := left.lo * right.hi
    let hl := left.hi * right.lo
    let hh := left.hi * right.hi
    round (lowerEndpoint (lowerEndpoint ll lh) (lowerEndpoint hl hh))
      (upperEndpoint (upperEndpoint ll lh) (upperEndpoint hl hh))

/-- Test whether the interval lies strictly on one side of zero. -/
def separated (interval : SI) : Bool :=
  !nonnegative interval.hi || positive interval.lo

end ShiftedGrid

namespace ShortTaylor

/-- Product for a nonpositive left interval and nonnegative right interval. -/
def mulNonpositive (left right : SI) : SI :=
  ShiftedGrid.round (left.lo * right.hi) (left.hi * right.lo)

/-- Product of two nonnegative intervals. -/
def mulNonnegative (left right : SI) : SI :=
  ShiftedGrid.round (left.lo * right.lo) (left.hi * right.hi)

/-- Three Horner steps for the successive negative, positive and negative accumulators. -/
def hornerThree (constantTerm linear quadratic tailBounds square : SI) : SI :=
  let high := SI.add quadratic (mulNonpositive tailBounds square)
  let middle := SI.add linear (mulNonnegative high square)
  SI.add constantTerm (mulNonpositive middle square)

/-- Bound the trigonometric intervals using three cell-dependent Horner steps. -/
def trig (input : SI) : SI × SI :=
  let square := ShiftedGrid.mulRight input input
  let error : SI := ⟨-27, 27⟩
  let cosine := hornerThree ⟨1073741824, 1073741825⟩ ⟨-536870912, -536870911⟩
    ⟨44739242, 44739243⟩ ⟨-1491309, -1464677⟩ square
  let sine := hornerThree ⟨1073741824, 1073741825⟩ ⟨-178956971, -178956970⟩
    ⟨8947848, 8947849⟩ ⟨-213045, -210084⟩ square
  (SI.add cosine error, SI.add (ShiftedGrid.mulRight sine input) error)

/-- Divide the grid endpoints by two with outward rounding. -/
def half (x : SI) : SI := ⟨x.lo >>> (1 : Nat), -((-x.hi) >>> (1 : Nat))⟩

/-- Divide the grid endpoints by four with outward rounding. -/
def quarter (x : SI) : SI := ⟨x.lo >>> (2 : Nat), -((-x.hi) >>> (2 : Nat))⟩

/-- Evaluate the scaled residuals with their fixed binary-grid constants
and power-of-two divisors. -/
def residuals (phi theta cosinePhi sinePhi cosineTheta sineTheta : SI) : SI × SI :=
  let multiply := ShiftedGrid.mul
  let subtract := fun a b => SI.add a (SI.neg b)
  let twice := fun (x : SI) => (⟨2 * x.lo, 2 * x.hi⟩ : SI)
  let triple := fun (x : SI) => (⟨3 * x.lo, 3 * x.hi⟩ : SI)
  let one : SI := ⟨1073741824, 1073741825⟩
  let oneHalf : SI := ⟨536870912, 536870913⟩
  let halfPi : SI := ⟨1686629713, 1686629714⟩
  let delta := subtract theta phi
  let halfDelta := half delta
  let base := SI.add (SI.add (subtract (subtract halfPi phi) theta) halfDelta)
    (quarter (multiply delta delta))
  let onePlusHalfDelta := SI.add one halfDelta
  let denominator := subtract cosinePhi (multiply onePlusHalfDelta sinePhi)
  let numerator := SI.add (subtract (SI.add sinePhi oneHalf) (half cosinePhi))
    (multiply base sinePhi)
  let twiceNumeratorB := twice (SI.add (multiply numerator onePlusHalfDelta)
    (multiply base denominator))
  let deltaMinusOne := subtract delta one
  let cosinePhiProduct := multiply cosinePhi denominator
  let sinePhiProduct := multiply sinePhi denominator
  let first := SI.add
    (SI.add (SI.add (SI.add
      (subtract (multiply numerator (subtract cosineTheta cosinePhi))
        (multiply twiceNumeratorB sinePhi))
      (multiply (multiply deltaMinusOne cosineTheta) denominator))
      (SI.neg (multiply sineTheta denominator)))
      cosinePhiProduct) sinePhiProduct
  let second := SI.add
    (SI.add (SI.add (SI.add
      (subtract (multiply numerator (SI.add (triple sineTheta) sinePhi))
        (multiply twiceNumeratorB cosinePhi))
      (multiply (multiply (triple deltaMinusOne) sineTheta) denominator))
      (multiply (triple cosineTheta) denominator))
      (SI.neg sinePhiProduct)) cosinePhiProduct
  (first, second)

namespace DyadicReplay

/-- Try bounded Taylor replay on the rounded integer intervals. -/
def checkGrid (phi theta : SI) : Bool :=
  bif ShiftedGrid.positive phi.lo && ShiftedGrid.positive theta.lo &&
      ShiftedGrid.endpointLE phi.hi denominator && ShiftedGrid.endpointLE theta.hi denominator then
    let phiTrig := trig phi
    let thetaTrig := trig theta
    let bounds := residuals phi theta phiTrig.1 phiTrig.2 thetaTrig.1 thetaTrig.2
    ShiftedGrid.separated bounds.1 || ShiftedGrid.separated bounds.2
  else false

/-- Either endpoint can witness that either residual interval excludes zero. -/
inductive ResidualSide where
  | firstPositive
  | firstNegative
  | secondPositive
  | secondNegative

/-- Test the selected endpoint of the selected residual interval. -/
def ResidualSide.separates (side : ResidualSide) (bounds : SI × SI) : Bool :=
  match side with
  | .firstPositive => ShiftedGrid.positive bounds.1.lo
  | .firstNegative => !ShiftedGrid.nonnegative bounds.1.hi
  | .secondPositive => ShiftedGrid.positive bounds.2.lo
  | .secondNegative => !ShiftedGrid.nonnegative bounds.2.hi

private theorem ResidualSide.separates_sound (side : ResidualSide) (bounds : SI × SI)
    (checked : side.separates bounds = true) :
    (ShiftedGrid.separated bounds.1 || ShiftedGrid.separated bounds.2) = true := by
  cases side
  · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr checked)))
  · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl checked)))
  · exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.or_eq_true_iff.mpr (Or.inr checked)))
  · exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.or_eq_true_iff.mpr (Or.inl checked)))

/-- Replay only the endpoint whose sign certifies separation. -/
def checkGridSide (side : ResidualSide) (phi theta : SI) : Bool :=
  bif ShiftedGrid.positive phi.lo && ShiftedGrid.positive theta.lo &&
      ShiftedGrid.endpointLE phi.hi denominator && ShiftedGrid.endpointLE theta.hi denominator then
    let phiTrig := trig phi
    let thetaTrig := trig theta
    side.separates (residuals phi theta phiTrig.1 phiTrig.2 thetaTrig.1 thetaTrig.2)
  else false

/-- The selected endpoint implies the original check succeeds on the same rectangle. -/
theorem checkGrid_of_checkSide (side : ResidualSide) (phi theta : SI)
    (checked : checkGridSide side phi theta = true) : checkGrid phi theta = true := by
  unfold checkGridSide at checked
  unfold checkGrid
  simp only [Bool.cond_eq_ite] at checked ⊢
  split at checked
  next domain =>
    rw [ite_eq_left domain]
    exact side.separates_sound _ checked
  next => contradiction

/-- A rounded rectangle on which the short Taylor check excludes zero. -/
structure CheckedRectangle where
  /-- First angle bounds on the binary grid. -/
  phi : SI
  /-- Second angle bounds on the binary grid. -/
  theta : SI
  /-- The kernel-checked residual sign for the entire rectangle. -/
  checked : checkGrid phi theta = true

/-- Test interval containment by comparing the four grid endpoints directly. -/
def coversGrid (outer inner : SI) : Bool :=
  ShiftedGrid.endpointLE outer.lo inner.lo && ShiftedGrid.endpointLE inner.hi outer.hi

/-- A spatial index with a single checked residual endpoint at each covered leaf. -/
inductive RectangleCover where
  | empty
  | covered (side : ResidualSide) (phi theta : SI)
  | splitPhi (cut : ℤ) (lower upper : RectangleCover)
  | splitTheta (cut : ℤ) (lower upper : RectangleCover)

/-- Verify the residual endpoint of every rectangle in the index. -/
def RectangleCover.check : RectangleCover → Bool
  | .empty => true
  | .covered side phi theta => checkGridSide side phi theta
  | .splitPhi _ lower upper | .splitTheta _ lower upper => lower.check && upper.check

/-- Select a rectangle together with its verified sign. Each level compares one coordinate. -/
def RectangleCover.find : (cover : RectangleCover) → cover.check = true →
    (phi theta : ℤ) → Option CheckedRectangle
  | .empty, _, _, _ => none
  | .covered side phi theta, checked, _, _ =>
    some ⟨phi, theta, checkGrid_of_checkSide side phi theta checked⟩
  | .splitPhi cut lower upper, checked, phi, theta =>
    bif ShiftedGrid.endpointLE phi cut then lower.find (Bool.and_eq_true_iff.mp checked).1 phi theta
    else upper.find (Bool.and_eq_true_iff.mp checked).2 phi theta
  | .splitTheta cut lower upper, checked, phi, theta =>
    bif ShiftedGrid.endpointLE theta cut then
      lower.find (Bool.and_eq_true_iff.mp checked).1 phi theta
    else upper.find (Bool.and_eq_true_iff.mp checked).2 phi theta

end DyadicReplay

end ShortTaylor

end GerverSofa.PartE.FixedPointResiduals.BinaryGrid
