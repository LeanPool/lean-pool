/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TestingTail

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: ν approximate retractions U → B from Corollary 6.16
- excerpt: aec.tex 3013 "Choose ν distinct indices from the family in Corollary 6.16, and write the
  corresponding approximate retractions as r_j : U → A (j < ν) such that each a ∈ A is fixed by all
  but finitely many of them."
- note: piece of `infra_79s_retraction_pair`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Corollary 6.16 at the larger level, restricted to `ν` indices. -/
theorem infra_79s_rp_family {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (_hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ (B U : W.Object l hl)
        (f : SystemArrow K S (W.asSystem hl B) (W.asSystem hl U))
        (_hf : W.permitted (X := B) (Y := U) f),
      ∃ (ιs : Type u) (r : ιs → SystemArrow K S (W.asSystem hl U) (W.asSystem hl B)),
        (∀ i, W.permitted (X := U) (Y := B) (r i)) ∧ #ιs = ν ∧
        ∀ a : Occurrence K S (W.asSystem hl B),
          Finite {i : ιs // (r i).onVertex a.1 (f.onVertex a.1 a.2) ≠ a.2} := by
  classical
  obtain ⟨D⟩ := infra_72_testing_tail W hW T5 hT5
  refine ⟨D.T, D.subclass, ?_⟩
  intro ν l hνT hlT hν hl hνl B U f hf
  -- Corollary 6.16 at the level of `B` (the retraction field of the testing tail)
  obtain ⟨R⟩ := D.retract hlT B U f hf
  -- choose `ν` indices of the family
  obtain ⟨s, hs⟩ := Cardinal.le_mk_iff_exists_set.1 (hνl.trans_eq R.index_card.symm)
  refine ⟨s, fun i => R.retr i.val, fun i => R.retr_arrow i.val, hs, fun a => ?_⟩
  have hfin := R.almost_id a
  exact Finite.of_injective
    (fun i : {i : s // (R.retr i.val).onVertex a.1 (f.onVertex a.1 a.2) ≠ a.2} =>
      (⟨i.val.val, i.property⟩ :
        {j : R.index // (R.retr j).onVertex a.1 (f.onVertex a.1 a.2) ≠ a.2}))
    (fun x y h => by
      have h' := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h'))

end
end AEC
