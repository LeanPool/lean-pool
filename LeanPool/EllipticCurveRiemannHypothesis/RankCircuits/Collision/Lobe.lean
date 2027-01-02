/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.Backbeat
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.Whirr
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.Session

/-! # Lobes of returns on slots -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth

open Assembly Window Por Square Square.Prism

/-- The grove with the prime of the return `e` and the band endpoints of the slot `s`. -/
def lobe (e : Assembly.Return) (s : Slot) : Grove where
  prime := e.p
  a := s.a
  b := s.b

namespace Lobe

variable {e : Assembly.Return} {lo hi : Strip} {ξ ε : ℝˢ} {s t : Slot}
    (h : Cell ξ (lo.slot ε) (hi.slot ε) s t)
    (pair : e.Pair hi lo) (he : 0 < ε)
include h he

lemma sectors : Sector ξ ε s ∧ Sector ξ ε t := by
  trop only [h.sizes (lo.sized he) (hi.sized he)]

lemma low (e) : (lobe e s).Tag ε 0 s :=
  ⟨by simp [lobe], by simp [lobe],(sectors h he).1.2.2⟩

lemma well (e) : (lobe e s).Well ξ :=
  ⟨(sectors h he).1.1,s.lt,by rw [← (low h he e).ell]; exact (sectors h he).1.2.1⟩

include pair

lemma high : (lobe e s).Tag ε e.gapN t := by
  obtain ⟨a,b,_⟩ := h.dilates (pair.dilates he)
  have m : (lobe e s).p.num ^ (e.gapN:ℤ) = e.prime.num ^ (std e.gapN) := by
    change e.prime.num ^ _ = _
    standardize; rw [zpow_natCast]
  exact ⟨by rw [m,a,mul_comm]; rfl, by rw [m,b,mul_comm]; rfl,(sectors h he).2.2.2⟩

lemma pitches : ∃ y, hi.x ≤ y ∧ Pitch s.a (y - e.gap) ∧ Pitch t.a y := by
  have l : std (Real.exp hi.x) ≤ t.a := by
    have l : (hi.slot ε).a ≤ t.a := by trop [h.right]
    rwa [Strip.slot_a] at l
  have t0 := has_sts (sectors h he).2.1.2.1
  have m := ((HasSt.of_std _).le t0).mpr (.of_le l)
  have p := Real.exp_log ((Real.exp_pos hi.x).trans_le m)
  refine ⟨_,Real.exp_le_exp.mp (m.trans_eq p.symm),?_,?_⟩
  · rw [Pitch,Real.exp_sub,p]
    have d := h.dilates (pair.dilates he)
    rw [e.gap_pow] at d
    have g : std (Real.exp e.gap) ≠ 0 := by standardize; positivity
    have j := t0.div (.of_std _) (Real.exp_ne_zero e.gap)
    rw [show s.a = t.a / std (Real.exp e.gap) by rw [d.1,mul_div_cancel_left₀ _ g]]
    exact j
  · rwa [Pitch,p]

end Lobe
end OAI.NumberTheory.RankCircuits.Collision
