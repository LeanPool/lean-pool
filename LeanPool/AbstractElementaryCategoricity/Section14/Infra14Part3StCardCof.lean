/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.LiftStage

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:291-299
- step: Here are the cardinal calculations at proper stages.
- excerpt: If κ is a regular limit cardinal, there are fewer than κ earlier stages at every i < δ =
  κ. Regularity bounds their sizes and their union by a cardinal below κ. ... If κ is singular, at
  a proper stage i < δ fewer than cf(κ) earlier cardinals have been used. Their supremum is
  therefore below κ. Both that supremum and |i| have a common cardinal bound below κ ... Their
  maximum bounds the union and can be used in choosing χ.

The cardinal calculation behind the three cases (successor, regular limit, singular) of aec.tex
5276–5280: fewer than cf(κ) cardinals below κ have sum below κ. INTERPRETATION (Dec 15): the
paper's case split is the case analysis of this single bound; the successor case ("Every proper
stage index has cardinality at most τ") is the instance cf(τ⁺) = τ⁺.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_3_st_card_cof {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {ι : Type u}
    (hι : #ι < κ.ord.cof) (a : ι → Cardinal.{u}) (ha : ∀ i, a i < κ) :
    Cardinal.sum a < κ := by
  have hsup : ⨆ i, a i < κ := Cardinal.iSup_lt_of_lt_cof_ord hι ha
  have hικ : #ι < κ := hι.trans_le (Ordinal.cof_ord_le κ)
  refine (Cardinal.sum_le_lift_mk_mul_iSup a).trans_lt ?_
  rw [Cardinal.lift_id]
  exact Cardinal.mul_lt_of_lt hκ hικ hsup

end
end AEC
