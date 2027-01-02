/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Sector.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Fee.Flags

/-! # Fees and lift prices -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet
open scoped BigOperators

namespace Coh
variable (W : Coh)

/-- The fee `2 * W.cost A X / (T * W.r A)` of a cut at time `T`. -/
def fee (T : ℝ) (A : W.C.Ob) (X : W.G.Back.Cut) : ℝ :=
  2 * W.cost A X / (T * W.r A)

/-- The integral over `t` of the fee of the cuts of the flag `x`. -/
def feeF [W.Metric] (T : ℝ) (A : W.C.Ob) (x : W.G.Back.NFlag) : ℝ :=
  ∫ t, W.fee T A (x.cut t)

/-- The average over `i` of the fees of the cuts `X i`. -/
def delta {ι : Type*} [Fintype ι] (T : ℝ) (A : W.C.Ob) (X : ι → W.G.Back.Cut) : ℝ :=
  𝔼 i, W.fee T A (X i)

/-- The average over `i` of the flag fees of the flags `x i`. -/
def deltaF [W.Metric] {ι : Type*} [Fintype ι] (T : ℝ) (A : W.C.Ob) (x : ι → W.G.Back.NFlag) : ℝ :=
  𝔼 i, W.feeF T A (x i)

namespace Place
variable {W} (v : W.Place)

/-- The distance between the bar cut of `X` and `Y` over `T * W.r A`, plus the fee of `X`. -/
def liftBill (T : ℝ) (A : W.C.Ob) (Y : W.C.Back.Cut) (X : W.G.Back.Cut) : ℝ :=
  W.bmass.d1 (v.bar T A X) Y / (T * W.r A) + W.fee T A X

/-- The infimum of the lift bills of `Y` over the regular cuts `X` of `A`. -/
def liftPrice (T : ℝ) (A : W.C.Ob) (Y : W.C.Back.Cut) : ℝ :=
  sInf (v.liftBill T A Y '' {X | W.Regular A X})

/-- The integral over `t` of the lift prices of the bar cuts of the cuts of `x`. -/
def liftPriceF [W.Metric] (T : ℝ) (A : W.C.Ob) (x : W.G.Back.NFlag) : ℝ :=
  ∫ t, v.liftPrice T A (v.bar T A (x.cut t))

end Place
end Coh

namespace C14.Sector
variable {W : Coh} {ι : Type*} [Fintype ι] (Z : Sector W ι)

/-- The lift price of the bar of the sum of the `X i` on `A * Z.E`, plus the average fee `W.delta`.
-/
def price (v : W.Place) (T : ℝ) (A : W.C.Ob) (X : ι → W.G.Back.Cut) : ℝ :=
  v.liftPrice T (A * Z.E) (v.bar T (A * Z.E) (Z.sum X)) + W.delta T A X

/-- The integral over `t` of the price of the cuts of the flags `x i`. -/
def priceF [W.Metric] (v : W.Place) (T : ℝ) (A : W.C.Ob)
    (x : ι → W.G.Back.NFlag) : ℝ :=
  ∫ t, Z.price v T A (fun i => (x i).cut t)

end C14.Sector
end OAI.NumberTheory.BSD.RADCOM
