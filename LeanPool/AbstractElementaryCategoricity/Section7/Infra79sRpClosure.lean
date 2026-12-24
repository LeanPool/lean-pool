/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralRetractionPair

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: the countable closure construction giving level-ν A' ≤ U' with r_j[U'] ⊆ A'
- excerpt: aec.tex 3015-3020 "Use mixed Löwenheim--Skolem to choose level-ν subobjects A' ≤ U' of A
  ≤ U which contain I_p, b in their indicated places and satisfy r_j[U'] ⊆ A' (j < ν). (6) Here is
  the closure construction. Start with level-ν sections containing the desired entries. From the
  current top of size ν, adjoin to the next base all its images under the ν selected maps; there
  are at most ν · ν = ν coordinates. Enlarge the next top to contain that base and the old top.
  Iterate countably many times and take unions. Same-level chain closure and the common upper bound
  clause into A, U give the pair and (6)."
- note: piece of `infra_79s_retraction_pair`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The closure construction of (6) for a given family of `ν` maps `U → B`. -/
theorem infra_79s_rp_closure {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ (X : W.Object ν hν) (B U : W.Object l hl)
        (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B))
        (_hι : W.permitted (X := X) (Y := B) ι)
        (f : SystemArrow K S (W.asSystem hl B) (W.asSystem hl U))
        (_hf : W.permitted (X := B) (Y := U) f)
        {uIdx : Type u} (bU : uIdx → Occurrence K S (W.asSystem hl U)), #uIdx < ν →
      ∀ (ιs : Type u) (r : ιs → SystemArrow K S (W.asSystem hl U) (W.asSystem hl B)),
        (∀ i, W.permitted (X := U) (Y := B) (r i)) → #ιs = ν →
      ∃ (A' U' : W.Object ν hν)
        (toA : SystemArrow K S (W.asSystem hν A') (W.asSystem hl B))
        (toU : SystemArrow K S (W.asSystem hν U') (W.asSystem hl U))
        (incl' : SystemArrow K S (W.asSystem hν A') (W.asSystem hν U'))
        (b' : uIdx → Occurrence K S (W.asSystem hν U')),
        W.permitted (X := A') (Y := B) toA ∧ W.permitted (X := U') (Y := U) toU ∧
        W.permitted (X := A') (Y := U') incl' ∧
        (∀ v, (f.onVertex v).comp (toA.onVertex v) = (toU.onVertex v).comp (incl'.onVertex v)) ∧
        (∀ k, bU k = ⟨(b' k).1, toU.onVertex (b' k).1 (b' k).2⟩) ∧
        (∀ v x, ∃ y, toA.onVertex v y = ι.onVertex v x) ∧
        (∀ v i (x : ((W.asSystem hν U').obj v).carrier),
          ∃ y, toA.onVertex v y = (r i).onVertex v (toU.onVertex v x)) := by
  classical
  refine ⟨T5, ⟨subset_rfl, hT5.2.1, hT5.2.2⟩, ?_⟩
  intro ν l _ _ hν hl hνl X B U ι hι f hf uIdx bU hU ιs r hr hιs
  obtain ⟨A, V, g, hg, hsq, hsA, htV, hrA⟩ :=
    General.exists_retraction_closed_pair (hν := hν) hW.2.1 hW.1 hνl f hf hιs.le r
      (Set.range ι.mapOcc) (mk_range_le.trans (General.cardOcc X))
      (Set.range bU) (mk_range_le.trans hU.le)
  have hsig {Y : W.Object ν hν} (j : SystemArrow K S (W.asSystem hν Y) (W.asSystem hl B))
      {v : S.Vertex} {z : ((W.asSystem hl B).obj v).carrier}
      (h : (⟨v, z⟩ : Occurrence K S (W.asSystem hl B)) ∈ Set.range j.mapOcc) :
      ∃ y, j.onVertex v y = z := by
    obtain ⟨⟨w, y⟩, he⟩ := h
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp he
    exact ⟨y, eq_of_heq he⟩
  have hb : ∀ k, ∃ o : Occurrence K S (W.asSystem hν V.obj), V.into.mapOcc o = bU k :=
    fun k => htV ⟨k, rfl⟩
  choose b' hb' using hb
  refine ⟨A.obj, V.obj, A.into, V.into, g, b', A.permitted, V.permitted, hg, ?_, ?_, ?_, ?_⟩
  · intro v
    exact (congrArg (fun a => a.onVertex v) hsq).symm
  · intro k
    exact (hb' k).symm
  · intro v x
    exact hsig A.into (hsA ⟨⟨v, x⟩, rfl⟩)
  · intro v i x
    exact hsig A.into (hrA i ⟨⟨v, V.into.onVertex v x⟩, ⟨⟨v, x⟩, rfl⟩, rfl⟩)

end
end AEC
