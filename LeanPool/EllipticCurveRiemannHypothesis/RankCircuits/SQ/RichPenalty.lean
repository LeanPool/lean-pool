/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Penalty
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Meet

/-! # Richness of masks and penalties -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ

open Growth NSA Tally HX

open HX.Obj

variable {G : Scale} {κH : HX.Sig G} {H : HX G κH} [H.Wealth]
  {I : NSA.Obj.{0}} {P : NSA.Obj.{3}}
  {V : P → H.Obj} {A : ∀ p, I → (V p).Sub}

namespace HP

open scoped Classical in
attribute [local rich_unfold] cols constraints K response

open scoped Classical in
@[rich] theorem rich_mask {t : P → Token G I} (hv : Petit V)
    (ha : Richly A) (ht : Petit t) :
    Richly (fun p => mask (A p) (t p)) := by
  unfold mask
  rich

end HP

variable [Testable I]

open scoped Classical in
theorem penalty_low [Nonempty I] {f : P → I → G.R} (l : Legal f)
    (r : Penalty (fun x : P ×ᵢ I => f (ifst x) (isnd x))) :
    Penalty (fun p => low (f p)) := by
  have h (p : P) := low_spec (show Legal (f p) by legal)
  refine Reward.is_max (f := (fun p i => -f p i))
    (fun p i => neg_le_neg ((h p).2 i)) (fun p => ?_) r
  obtain ⟨i,e⟩ := (h p).1
  exact ⟨i,by rw [e]⟩

open scoped Classical in
@[rich] theorem penalty_penalty [HFinite I] [Nonempty I] [Testable (HP.Hist G I)]
    {c : P → G.R} (hv : Petit V)
    (ha : Richly (fun p i => A p i)) (hc : Petit c) :
    Penalty (fun p => penalty (c p) (A p)) := by
  change Richly A at ha
  unfold penalty
  refine penalty_low (by rich) ?_
  unfold expected toll avg
  rich

end OAI.NumberTheory.RankCircuits.SQ
