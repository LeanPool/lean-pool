/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Hinge.Wind

/-! # Credit and gain of open hinges -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

namespace Hinge
variable {p : Pile t r a} (h : Hinge p)

open scoped Classical in
lemma ready : h.τ.Ready (tap h.gas (-1)) (tap h.pair.sig) := h.center_good

open scoped Classical in
/-- Peel at center, freezing fuel at -1. -/
abbrev openFrame : t.Frame r := ⟨_,_,h.ready.after⟩

open scoped Classical in
/-- The track of the open frame on `a.prod a` built from the hinge's pair tune. -/
abbrev jewel : h.openFrame.Track (a.prod a) := ⟨_,h.pair.tune,.refl⟩

open scoped Classical in
/-- Center charge minus baseline (negative fuel rate). -/
def credit := h.τ.charge (tap h.gas (-1)) (tap h.pair.sig) + h.fuel

open scoped Classical in
lemma credit_large : h.gain ≤ t.arm * h.credit :=
  h.head.trans (mul_le_mul_of_nonneg_left
    (add_le_add (h.center_good.cold.mono h.ready.order.cold
      (add_le_add le_rfl (by simp [tap]))) le_rfl) t.arm_pos.le)

open scoped Classical in
lemma credit_nn : 0 ≤ h.credit :=
  nonneg_of_mul_nonneg_right (h.gain_nn.trans h.credit_large) t.arm_pos

open scoped Classical in
lemma cut {k Y s} (bid : h.τ.Bid none (tap h.gas (-k) + Y) s)
    (good : h.openFrame.τ.Good Y) :
    h.openFrame.τ.p Y ≤ s + k*h.fuel - k*h.credit := by
  apply ((bid.down ?_).peel_cold (A := tap h.gas (-1)) (B := tap h.pair.sig) (s := k) good).trans
  · unfold credit; exact le_of_eq (by ring)
  simp [tap]

open scoped Classical in
lemma value : 2*p.e ≤ h.jewel.H := by
  have g : h.openFrame.τ.Good (tap h.pair.sig) := h.openFrame.good
  have e := rebate (show h.openFrame.τ.Good (tap h.pair.sig + 0) by rw [add_zero]; exact g)
    (by simp)
  rw [add_zero,add_zero] at e
  change 0 ≤ _ + h.jewel.H at e
  linarith only [e,h.cut h.tail (g.stamp _),h.credit_nn]

open scoped Classical in
/-- Peel at scale arm, saving full gain on ramp. -/
lemma drop : h.openFrame.τ.p (t.run _ h.pair.sig) ≤ 2*p.ramp - h.gain := by
  linarith only [h.cut h.incline (good_run _ _ h.openFrame.good),h.credit_large]

end Hinge
end OAI.NumberTheory.EllipticRank.Gate
