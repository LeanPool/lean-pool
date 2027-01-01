/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Boot
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Reach
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Coupon and test capacity constants -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable {z : Archive}

open ScaleSeq Param

/-- The constant `Q 1500`. -/
@[trop_unfold] abbrev couponCap := Q 1500
/-- The constant `100 * Q 30000`. -/
@[trop_unfold] abbrev testCap := 100 * Q 30000

/-- Bench with corrected price normalized by N, given cap. -/
def voucher (z : Archive) (s : Slot) (N : z.main.G.R) (C : ℝˢ) :
    Bench (wharf z s) (z.main.X s).Flag where
  pt := Flag.unitPt
  test F := F.box C
  cost F := -(z.torque.body s 0).dg F / N

namespace Cab
variable (F : Cab z)

/-- Scalar owned mast center. -/
def owned (s : Slot) (j : ℤˢ) (p : Param) :=
  (F.rod s j • F.lamp s (std p)).unitPt

/-- Unmarked recovery input at macro points, at wharf precision raw normalized corrected.
Coarse factor K allowed in nondiagonal; sharp horizontal for diagonal.

`a` horizontal coefficient (1 for Thin, 0 for Vertical). -/
structure Rent (s : Slot) (N : z.main.G.R) (a : ℝ) : Prop where
  sharp (p : Panel (Dot z.E)) (hp : p.Diagonal) :
    (voucher z s N couponCap).Recovery (F.toFlare.pt s (std p)) (a*p.charge)
  loose : ∃ K : ℝ, 1 ≤ K ∧ ∀ p : Panel (Dot z.E),
    (voucher z s N couponCap).Recovery (F.toFlare.pt s (std p)) (a*(K*p.charge))

/-- Recovery and Moreau lower from rotor.

`a` horizontal coefficient. `u` angle-width² (s.a for Thin, 1 for Vertical),
so price-unit N ∼νu. `p.θ` actual angle parameter. -/
structure Coupon (s : Slot) (N : z.main.G.R) (a : ℝ) (u : ℝˢ) : Prop where
  recover (p : Param) (j : ℤˢ) (h : HasSt (phase u j) p.θ) :
    (voucher z s N couponCap).Recovery (F.owned s j p)
      (a*(p.panel (Dot z.E)).charge + L z.rankR p)
  ray (p : Param) (hne : p.θ ≠ 0) (j : ℤˢ) (h : HasSt (phase u j) p.θ)
      (t : ℝ) (ht : 0 < t) :
    (voucher z s N testCap).Moreau (F.owned s j (step z.rankR p t))
      (L z.rankR p / (2*t)) (L z.rankR p * (1+b z.rankR*t/2))

/-- Target from MW. -/
structure Coupons : Prop where
  needle {s} : Needle s →
    F.Rent s (z.main.X s).volumeUnit 1 →
    F.Coupon s (z.main.X s).volumeUnit 1 s.a
  boot' : F.Rent boot (z.main.G.res boot.nu) 0 → F.Coupon boot (z.main.G.res boot.nu) 0 1

end Cab

end OAI.NumberTheory.RankCircuits.Assembly
