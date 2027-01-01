/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MW.Breeze.Seat
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MW.Wheel.Spin
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Vertical charts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Breeze
open NSA Growth ScaleSeq HX HX.Obj Square Igneous Freeze

open Assembly VF
open scoped Square.CastFees
variable {z : Archive}

namespace Seat
variable (D : Seat z) (F : Cab z)

/-- The `D.desk.s` component of the panel flag `F.Y (std p)`. -/
abbrev Y (p : Panel (Dot z.E)) := (F.Y (std p)).Y D.desk.s

variable {j : ℤˢ} {θ : ℝ} (h : HasSt (phase D.u j) θ)

/-- The palette (fruit) of the kiwi `D.fruit F h`. -/
abbrev chart := (D.fruit F h).fruit

theorem lit : (D.chart F h).Lit couponCap (D.Y F) := by
  have b := F.beacon D.shine
  exact (D.fruit F h).lit (D.cap F)
    (fun p => ((F.dawn (ns_std p)).boxY D.desk.s).mono (by trop))
    b.mirror.mirror (fun v n _ blue => (b.calibrated v n blue).std_calibrated)

theorem mark :
    (booth F.torch).play D.desk.s (D.chart F h).mark = F.rod D.desk.s j := by
  have e : plain z (Freeze.mark F.torch.c (j • F.torch.y)) =
      uniform (F.torch.flag (iconst _ j)) := by
    unfold plain Torch.flag
    standardize; rfl
  refine (D.fruit F h).mark_play.trans ?_
  change F.torch.cold D.desk.s (plain z (Freeze.mark F.torch.c (j • F.torch.y))) = _
  rw [e]; rfl

theorem own (p : Param) :
    ((D.chart F h).stake (D.Y F (p.panel (Dot z.E)))).unitPt =
    F.owned D.desk.s j p := by
  have e : std (p.panel (Dot z.E)) = HParam.dome z.E (std p) := by standardize; rfl
  unfold Palette.stake Basin.carry
  rw [mark,Y,e]
  rfl

theorem lease (C : ℝˢ) (X : D.desk.V.Flag) (f : ℝ) :
    D.desk.Lease C X f ↔ (voucher z D.desk.s D.N C).Recovery X.unitPt f := by
  unfold Stage.Lease Bench.Recovery Bench.Reach
  simp only [zero_add,D.fee]
  rfl

theorem moreau {X : D.desk.V.Flag} {w f : ℝ} (p : D.desk.Moreau X w f) :
    (voucher z D.desk.s D.N testCap).Moreau X.unitPt w f := by
  intro G t
  have q := p testCap (by rw [D.rate]; trop) G t
  rw [D.fee] at q
  exact q

theorem lets {a} (pos : 0 ≤ a) (r : F.Rent D.desk.s D.N a) :
    ∃ k, Palette.Lets D.desk couponCap (D.Y F) k := by
  obtain ⟨K,b,r⟩ := r.loose
  refine ⟨a*K,mul_nonneg pos (by linarith only [b]),fun p => ?_⟩
  rw [lease,mul_assoc]
  exact r p

end Seat
end OAI.NumberTheory.RankCircuits.MW.Breeze
