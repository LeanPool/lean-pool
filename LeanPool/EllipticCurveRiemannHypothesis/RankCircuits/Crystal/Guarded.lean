/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Crystal.Coupon
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Crystal.Overpass
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Crystal.Patrol
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Duet
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Stand

/-! # Coupon guarding of exposed points -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX

variable (z : Archive)

open Arena Tunnel
variable [z.Ukulele] [z.RichHarp]
variable {s : Slot} {l : Low s}

open Harp Dynamo Crystal.Port
variable {X : z.Z.Pt} {C : NSA.Obj.{0}} {c : ToneSpace z.E ⟶ᵢ C} {m n : Rod z.E}

variable {z} {q r : ℝˢ}

variable {f : z.k.Iris → ActorMat z.E} {u : (z.Pool s).Aut} {j : ℕˢ}

/-- From raw data on each relevant prime, an owe bound at the Pool. -/
theorem coupon_guarded (hX : z.Exposed l X) (mild : z.Mellow c X)
    (hm : z.Guarded X m q) (hn : z.Guarded X n r)
    (hu : z.Badge u f) (hj : j ≤ tiltBudget * Q 1300) {B : ℝˢ} {g : Scale} (scale : g ≤ gS)
    (each : ∀ p, z.Stop s p → ∃ d e, 0 ≤ d ∧ d ≤ roof z.E ∧ 0 ≤ e ∧ e ≤ roof z.E ∧
      gS.Mod (d * q) ∧ gS.Mod (e * r) ∧
      (∀ i : z.k.Iris, i.p = p → Raw c m n i j d e (f i)) ∧
      d*q*z.toot X m q + 8*(e*r*z.toot X n r) ≤ₐ[g.v] B) :
    ((u (z.onto l X)).owe (z.onto l X) (-gS.res (j / tiltBudget))).val ≤ₐ[g.v] B := by
  obtain ⟨-,v,hv,rfl,spec⟩ := hu
  have tr : Tracks (-(topS.res (j / tiltBudget))) (-(gS.res (j / tiltBudget))) := by rtrop
  refine overpass hX hX hv tr scale fun p hp => ?_
  obtain ⟨d,e,pd,bd,pe,be,md,me,raw,cost⟩ := each p hp
  have ready : Crystal.Port.Ready c m n p j d e v := by
    intro i eq
    rw [spec i (eq.symm ▸ hp)]
    exact raw i eq
  obtain ⟨A,B,sel,bound⟩ := coupon_prime hX.fits mild hm hn (z.stop_harbor l hp).1 hj
    pd bd pe be md me ready
  refine ⟨A,B,sel,?_⟩
  trop only [scale,bound,cost]

end OAI.NumberTheory.RankCircuits.Archive
