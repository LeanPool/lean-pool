/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6MergedNativeModel
public import LeanPool.ConservedThermalRegister.C200P6CompactGaussianCoreReadback

/-! # storage and readout Compact Gaussian Row Readback -/

@[expose] public section

namespace C200.P6.GaussianReadback
open C200.Coding C200.Coding.InnerBits C200.Coding.Resource C200.P6.Public

/-- Read back the address expression's output bits, charged work and width. -/
def viewExpr (h : Nat) (f : PKey → Nat) (e : Parameter.E) : Gaussian.AddressWord :=
  ((BExpr.tape h f e).bits, (BExpr.tape h f e).pay, BExpr.width h e)

private theorem addAddress_exact (h : Nat) (f : PKey → Nat) (a b : Parameter.E) :
    Gaussian.addAddress (viewExpr h f a) (viewExpr h f b) = viewExpr h f (.bin .plus a b) :=
  by
  simp only [Gaussian.addAddress, Gaussian.combine, viewExpr, add_eq, BExpr.tape, BExpr.width]
  rfl

private theorem mulAddress_exact (h : Nat) (f : PKey → Nat) (a b : Parameter.E) :
    Gaussian.mulAddress (viewExpr h f a) (viewExpr h f b) = viewExpr h f (.bin .times a b) :=
  by
  simp only [Gaussian.mulAddress, Gaussian.combine, viewExpr, product_exact, BExpr.tape,
    BExpr.width]
  rfl

private theorem subAddress_exact (h : Nat) (f : PKey → Nat) (a b : Parameter.E) :
    Gaussian.subAddress (viewExpr h f a) (viewExpr h f b) = viewExpr h f (.bin .cut a b) :=
  by
  simp only [Gaussian.subAddress, Gaussian.combine, viewExpr, clamp_eq, BExpr.tape,
    BExpr.width]
  rfl

private theorem maxAddress_exact (h : Nat) (f : PKey → Nat) (a b : Parameter.E) :
    Gaussian.maxAddress (viewExpr h f a) (viewExpr h f b) = viewExpr h f (.bin .max a b) :=
  by
  simp only [Gaussian.maxAddress, Gaussian.combine, viewExpr, compare_eq, BExpr.tape,
    BExpr.width]
  rfl

theorem address_exact (B : Box) (z : Int) (t : Rat) (h : Nat) (far : Bool) :
    Gaussian.address B.low B.high t z h far =
      (viewExpr h (Parameter.inputs B z t) (Parameter.numerator far),
        viewExpr h (Parameter.inputs B z t) Parameter.denominator) :=
  by
  cases far <;>
    simp only [Gaussian.address, Parameter.numerator, Parameter.denominator,
      Parameter.distance, Parameter.part, Parameter.left, Parameter.right, Parameter.scale,
      Bool.false_eq_true, ite_false, ite_true]
  all_goals
    simp only [← mulAddress_exact, ← addAddress_exact, ← subAddress_exact, ← maxAddress_exact]
    simp only [viewExpr, BExpr.tape, BExpr.width, Parameter.inputs, bitsOf_eq]

private theorem scaleWidth_exact (far : Bool) :
    Parameter.scaleWidth far = if far then 3565 else 1189 := by cases far <;> decide

theorem endpoint_exact (B : Box) (z : Int) (t : Rat) (h p : Nat) (far up : Bool) :
    Gaussian.endpoint B.low B.high t z h p far up =
      observe (Parameter.endpoint B z t h p far up) :=
  by
  simp only [Gaussian.endpoint, address_exact, ← scaleWidth_exact, viewExpr, value_eq,
    raw_exact, Parameter.endpoint, observe]

private theorem site_exact {b : Nat} (i : Sites b) : Gaussian.site i = site i := by
  cases i with
  | none => rfl
  | some i => obtain ⟨j, k⟩ := i; cases k <;> rfl

private theorem sumWords_exact (w : Nat) (a : List (List Bool)) :
    Gaussian.sumWords w a = observe (sumWords w a) := by
  induction a with
  | nil => rfl
  | cons a as ih =>
    have ih' := ih
    simp only [Gaussian.sumWords, add_eq] at ih'
    simp only [Gaussian.sumWords, List.foldr_cons, add_eq, ih', sumWords, observe]

/-- Read back the two endpoint circuit outputs at one Gaussian site. -/
def viewCells {b : Nat} (c : Cells b) (i : Sites b) :
    Routing.EndpointWord × Routing.EndpointWord :=
  (observe (c.get i).1, observe (c.get i).2)

theorem normalize_exact {b : Nat} (c : Cells b) :
    Gaussian.normalize b (viewCells c) = ((rowCircuit c).rows.get, (rowCircuit c).pay) :=
  by
  simp only [Gaussian.normalize, rowCircuit, partitionTape, numeralSum, preCell,
    SiteArray.get_build, gridShift, scanFee, cacheWidth, signedSites, shortTicks,
    sumWords_exact, viewCells, bitsOf_eq, observe, ← qr_eq_public_divide, clamp_eq, add_eq]
  congr 1
  funext i
  rw [SiteArray.get_build]

theorem row_exact (B : Box) (b H : Nat) :
    Gaussian.row B.low B.high B.cold B.hot b H =
      ((rowCircuit (Parameter.boxCells B b H)).rows.get,
        (rowCircuit (Parameter.boxCells B b H)).pay) :=
  by
  have view :
    (fun i : Sites b =>
        (Gaussian.endpoint B.low B.high B.cold (Gaussian.site i) (H + b + 1) b true false,
          Gaussian.endpoint B.low B.high B.hot (Gaussian.site i) (H + b + 1) b false true)) =
      viewCells (Parameter.boxCells B b H) :=
    by
    funext i
    simp only [viewCells, Parameter.boxCells, SiteArray.get_build, site_exact, endpoint_exact]
  rw [Gaussian.row, view, normalize_exact]

/-- With the existing native name validity, the same billed array has the
directed and residual-filled likelihood row used by the theorem. -/
theorem row_filled_fee_bound {B : Box} {b H : Nat} (fit : B.Fits H) (cold : 0 < B.cold)
    (hot : 0 < B.hot) :
    let r := Gaussian.row B.low B.high B.cold B.hot b H
    (∀ i, Routing.value (r.1 i) = filled (nativeCell B b b) (2 ^ b) i) ∧
      r.2 ≤ Parameter.boxFee H b :=
  by
  dsimp only
  rw [row_exact]
  simpa only [value_eq] using Parameter.box_row (b := b) fit cold hot

end C200.P6.GaussianReadback
