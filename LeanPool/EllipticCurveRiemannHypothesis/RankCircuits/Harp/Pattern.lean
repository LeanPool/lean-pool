/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Words
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spectral.Pattern

/-! # Leaf patterns and stamps -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Pattern

open EC Igneous Square NSA Growth IPred
variable {E : Env} {I J C : Obj.{0}}

open scoped Classical in
/-- The leaves: `J` paired with a predicate on `I` and a tone. -/
abbrev Leafs (E : Env) (I J : Obj.{0}) :=
  J ×ᵢ (IPred I ×ᵢ ToneSpace E)

open scoped Classical in
/-- Internal coefficients. -/
abbrev Ink (E : Env) (I J : Obj.{0}) :=
  Leafs E I J ⟶ᵢ (field E).K

variable (c : ToneSpace E ⟶ᵢ C) (h : Book E J) (x : Book E I)
  (u : IPred (IPred I)) (e : Ink E I J)

open scoped Classical in
/-- The internal stamp book of predicates, from the spectral pattern. -/
@[internal] def stamp : Book E (IPred I) := ★(Spectral.Pattern.stamp x u)

open scoped Classical in
/-- Pages of a framed form. High on the outside, then applicable word, then patch. -/
@[internal] def score : Book E (Leafs E I J) :=
  overlay h (overlay (stamp x u) (patchBook c))

open scoped Classical in
/-- Form evaluation. -/
@[internal] def sing : Line E :=
  blend (score c h x u) e

open scoped Classical in
/-- An ink is soft when every coefficient has moderate Weil height. -/
def SoftInk (e : Ink E I J) := ∀ r, heightS.Mod (NF.weil (e r))

open scoped Classical in
theorem stamp_apply (r) :
    stamp x u r = if r ∈ u then word x r else 0 := by
  split <;> rename_i m <;> standardize with m <;> simp [Spectral.Pattern.stamp,m]

variable {x h e}

open scoped Classical in
theorem portable_stamp (small : alto.Small I) (cheap : CheapBook x) :
    Portable (stamp x u) := by
  refine ⟨ipred_small small, fun r => ?_⟩
  rw [stamp_apply]; split
  · exact (cheap.word small).cheap r
  · exact soft_zero

open scoped Classical in
theorem portable_score (p : Portable h) (small : alto.Small I) (cheap : CheapBook x) :
    Portable (score c h x u) :=
  p.overlay ((portable_stamp u small cheap).overlay (portable_patchBook c))

open scoped Classical in
theorem soft_sing (p : Portable h) (small : alto.Small I) (cheap : CheapBook x)
    (hw : SoftInk e) : Soft (sing c h x u e) :=
  Written.soft ⟨e,hw,rfl⟩ (portable_score c u p small cheap)

variable (x h e) [a : HFinite I] [b : HFinite J]

open scoped Classical in
/-- Linearity in stamps. -/
theorem sing_lin (y) (v w) (A : Line E)
    (lin : ∀ r, stamp x u r = stamp y v r + A * stamp y w r) :
    sing c h x u e = sing c h y v e + A * sing c h y w e := by
  standardize with lin a b
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  simp only [finsum_eq_sum_of_fintype,Spectral.overlays]
  funext p
  rw [Pi.add_apply,Pi.mul_apply,Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [lin,Pi.add_apply,Pi.mul_apply]; ring

end OAI.NumberTheory.RankCircuits.Harp.Pattern
