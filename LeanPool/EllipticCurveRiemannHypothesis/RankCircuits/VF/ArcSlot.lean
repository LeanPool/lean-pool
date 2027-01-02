/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Extracted for OAI.NumberTheory.EllipticRank from Recenter. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Square.Stamp
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.VF.Spiral

/-! # Existence and shares of slots on an arc -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth Square

variable {p : HPrime} {x : ℝˢ}
variable {a b : ℝˢ}

lemma slot_exists (ha : 0 < a) (ab : a < b) (short : b ≤ 2 * a) (tx : 0 < x) :
    ∃ s : Slot, s.a = a ∧ s.b = b ∧ s.t = x := by
  refine ⟨Slot.mk (HB.mk a b ha ab) x tx (by simpa), ?_⟩
  simp [Slot.a, Slot.b]

lemma SliceOK.share_mod (r : SliceOK p a b) (g : Scale) :
    g.Mod (share p a b) := by trop only [r.share_nonneg,r.share_le]

lemma slot_slice (p : HPrime) (s : Slot) : SliceOK p s.a s.b :=
  ⟨s.a_pos,s.lt.le,s.b_le.trans (by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left p.num_two_le s.a_pos.le)⟩

lemma slot_share (p : HPrime) (s : Slot) : s.t * p.log * share p s.a s.b = s.mu := by
  have e : hlog (s.b/s.a) = s.ell := by standardize; rfl
  rw [share,e,mul_assoc,mul_div_cancel₀ _ p.log_pos.ne']
  rfl

end OAI.NumberTheory.RankCircuits.VF
