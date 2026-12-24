/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sAnchorTransport
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sIdSection
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sIdSeq
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sIdTesting
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedCongr
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- source: source/openai-tex/build/sections/07-isolation.tex:577-580
- step: The retained anchors and bounded diagram homogeneity identify its marginal with the
  original p by an isomorphism A' ≃ X.
- note: general-scheme version of `infra_79_identify` / `infra_79_identify_bounded`
  (single-model). The anchors are retained because `A'` contains the image of `X`
  (aec.tex 3015: "choose level-ν subobjects A' ≤ U' of A ≤ U which contain I_p, b in their
  indicated places").
- excerpt: The retained anchors and bounded diagram homogeneity identify its marginal with the
  original p by an isomorphism A' ≃ X. Transport gives the required object over X.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Aligning along the identity does nothing. -/
theorem infra_79s_alignJoint_refl {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {idx ι : Type u} {X : SystemObject K S} (xs : idx ⊕ ι → Occurrence K S X) :
    alignJoint (Equiv.refl idx) xs = xs := by
  funext t
  rcases t with i | j <;> rfl

/-- **Theorem 7.9, identification (arbitrary scheme).** Let `bU` over `B` (level `λ`) realize
the tied-free lift along `ι : X → B` of a bounded `p` over `X` (level `ν ≤ λ`, sufficiently
closed), and let `A' ≤ U'` at level `ν` sit in `B ≤ U` with `A' ⊇ ι[X]` and the mark `b'` in
`U'`. Then a structural isomorphism `φ : X ≅ A'` carries `p` to `tp(b'/A')`. -/
theorem infra_79s_identify {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ (X : W.Object ν hν) (p : TupleOver K S W hν X), #p.idx < ν → p.ν = ν →
      ∀ {B U : W.Object l hl}
        (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B))
        (hι : W.permitted (X := X) (Y := B) ι)
        (f : SystemArrow K S (W.asSystem hl B) (W.asSystem hl U))
        (hf : W.permitted (X := B) (Y := U) f)
        (bU : p.idx → Occurrence K S (W.asSystem hl U)),
        SameGaloisType p ((asTuple f hf bU).restrict ι hι) (Equiv.refl _) (Equiv.refl _) →
        General.IsTiedFreeMixed ι ((asTuple f hf bU).restrict ι hι) (asTuple f hf bU)
          (Equiv.refl _) →
      ∀ {A' U' : W.Object ν hν}
        (toA : SystemArrow K S (W.asSystem hν A') (W.asSystem hl B))
        (toU : SystemArrow K S (W.asSystem hν U') (W.asSystem hl U))
        (incl' : SystemArrow K S (W.asSystem hν A') (W.asSystem hν U')),
        W.permitted (X := A') (Y := B) toA → W.permitted (X := U') (Y := U) toU →
        (hincl' : W.permitted (X := A') (Y := U') incl') →
        (∀ v, (f.onVertex v).comp (toA.onVertex v) = (toU.onVertex v).comp (incl'.onVertex v)) →
      ∀ (b' : p.idx → Occurrence K S (W.asSystem hν U')),
        (∀ k, bU k = ⟨(b' k).1, toU.onVertex (b' k).1 (b' k).2⟩) →
        (∀ v x, ∃ y, toA.onVertex v y = ι.onVertex v x) →
        ∃ (φ : SystemArrow K S (W.asSystem hν X) (W.asSystem hν A'))
          (hφ : W.IsStructIso (X := X) (Y := A') φ),
          SameGaloisType p
            (asTuple (SystemArrow.comp φ incl')
              (W.comp φ incl' (W.structural_iso X A' φ hφ) hincl') b')
            (Equiv.refl _) (Equiv.refl _) := by
  obtain ⟨T1, h1, Hseq⟩ := infra_79s_id_seq W hW T5 hT5
  obtain ⟨T2, h2, Htest⟩ := infra_79s_id_testing W hW T5 hT5
  obtain ⟨T3, h3, Htrans⟩ := infra_79s_galois_trans W hW T5 hT5
  refine ⟨T1 ∩ T2 ∩ T3, (h1.inter h2).inter h3, ?_⟩
  rintro ν l ⟨⟨n1, n2⟩, n3⟩ ⟨⟨l1, l2⟩, l3⟩ hν hl hνl X p hidx hpν B U ι hι f hf bU hgal hT
    A' U' toA toU incl' htoA htoU hincl' hsq b' hbU hX
  have hpl : p.ν ≤ l := hpν.le.trans hνl
  let q : TupleOver K S W hl B := asTuple f hf bU
  obtain ⟨τ0, hτ0, htest⟩ := Htest ν l n2 l2 hν hl hνl #p.idx hidx
  obtain ⟨seq, hτ, hlen⟩ := Hseq ν l n1 l1 hν hl hνl ι hι q rfl hidx τ0 hτ0
  obtain ⟨φ, hφ, hans⟩ :=
    infra_79s_anchor_transport ι toA hι htoA q hT seq hX hidx hνl hlen
  have hc := W.comp φ toA (W.structural_iso X A' φ hφ) htoA
  -- `final`: the mark `b'` over `X` through `φ` and `A' ≤ U'`, hosted at the base level `ν`.
  have h32 := infra_79s_id_section φ hφ toA toU incl' f hf htoA htoU hincl' hsq bU b' hbU
  -- Bounded diagram homogeneity (aec.tex 3026): the level-`l` restriction along `ι` and the
  -- level-`ν` tuple `b'` over `φ` agree on all small queries, so Theorem 6.6 with one host at the
  -- base level (`infra_79s_id_testing`, Corollary 6.7) identifies them.
  have h13 : SameGaloisType (q.restrict ι hι)
      (asTuple (SystemArrow.comp φ incl')
        (W.comp φ incl' (W.structural_iso X A' φ hφ) hincl') b')
      (Equiv.refl _) (Equiv.refl _) := by
    refine htest X (q.restrict ι hι)
      (asTuple (SystemArrow.comp φ incl')
        (W.comp φ incl' (W.structural_iso X A' φ hφ) hincl') b')
      (Equiv.refl _) rfl rfl le_rfl (fun {β} Z0 hβ => ?_)
    have hβν : #β < ν := hβ.trans_lt hτ0
    have d1 := hans Z0 (hβ.trans hτ) hβν
    have hsum : #(p.idx ⊕ β) < ν := by
      rw [mk_sum, lift_id, lift_id]
      exact add_lt_of_lt (W.eligible_infinite ν hν) hidx hβν
    have d2 := infra_79s_diagramEq_of_sameGalois h32 Z0 hsum (hsum.trans_le hνl)
    rw [infra_79s_alignJoint_refl] at d2
    have d2' := (infra_79s_alignJoint_refl _) ▸ d2
    have key := W.diagram_trans _ _ _ _ _ _ d1 (W.diagram_symm _ _ _ _ d2')
    exact (infra_79s_alignJoint_refl (typeJoint (p := q.restrict ι hι) Z0)).symm ▸ key
  exact ⟨φ, hφ, Htrans ν l n3 l3 hν hl hνl X p (q.restrict ι hι)
    (asTuple (SystemArrow.comp φ incl') (W.comp φ incl' (W.structural_iso X A' φ hφ) hincl') b')
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) rfl hpl hνl hidx hgal h13⟩

end
end AEC
