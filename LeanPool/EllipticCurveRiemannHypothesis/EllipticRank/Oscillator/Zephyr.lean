/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Avenue
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Bard.House
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Stub
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Indicator
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Clearing harps on ferries -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX

open MW ScaleSeq Arena
open scoped Square.CastFees
variable (z : Archive) [z.main.C.FullStock]

theorem panel_clearHarp (F : z.craft z.mastHigh) (h : z.Afloat z.mastHigh F) :
    z.ClearHarp (z.Z.flashFlag (z.armada _ F)) := by
  apply z.clearHarp_of_invoice (z.Z.projects_flashFlag _)
  rw [Stage.invoice,HX.Obj.Sub.indicator_lift _ _]
  simp only [Square.Curve.Bundle.d_bot,sub_zero,z.harpFloor.mult_def]
  have b := z.main.panel_charge _ (z.dues _ _ h) z.harpFloor.k z.harpFloor.good
    (z.steady _ _ h (by trop))
  let d := (z.harpFloor.k.body z.harpFloor.s 0).d (z.armada _ F)
  change -(hiSlot.mu*hiSlot.nu) ≤ₐ[z.vf.f.v] d.val at b
  change (-(z.main.G.res (1/hiSlot.nu) * d)).val ≤ₐ[_] 0
  rtrop only [b]

attribute [local instance] avenue

theorem clear_raw : z.RawBaking z.ClearHarp := by
  intro u b h e
  let F : z.craft z.mastHigh := z.avenueFerry u b
  change z.ClearHarp (z.Z.flashFlag (z.canal _ F))
  rw [z.canal_eq _ F e]
  exact z.panel_clearHarp F h

end OAI.NumberTheory.RankCircuits.Archive
