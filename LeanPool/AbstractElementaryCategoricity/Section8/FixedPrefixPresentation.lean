/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.DDFixed
public import LeanPool.AbstractElementaryCategoricity.Section5.NamedPresentation
import LeanPool.AbstractElementaryCategoricity.Section6.Infra67sStripEmbed

/-! # Fixed prefix presentation -/

@[expose] public section

namespace AEC

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}

/-- Changing only the template leaves every occurrence and its distinguished label in place. -/
def DistinguishedData.withTemplate (DD : DistinguishedData W) (F : TermTemplate K S) :
    DistinguishedData (W.withTemplate F) :=
  ⟨DD.Label, DD.idx, DD.dat, DD.lab⟩

/-- On arbitrary objects (also at different levels), the fixed presentation gives
the same injective system of labels, not necessarily distinct occurrence values. -/
theorem DDFixedPres.objectLabels {DD : DistinguishedData W} (fix : DDFixedPres W DD)
    (arr : Section8Arrows W DD) :
    ∃ (ι : Type u) (l : ι → DD.Label), Function.Injective l ∧
      ∀ {μ} {hμ : μ ∈ W.eligible} (X : W.Object μ hμ),
        ∃ e : DD.idx X ≃ ι, ∀ i, DD.lab X i = l (e i) := by
  obtain ⟨fs, N, ft, l, hl, hfix⟩ := fix
  refine ⟨ft.ι, l, hl, ?_⟩
  intro μ hμ X
  let I := μ.ord.ToType
  have hI : #I = μ := Cardinal.mk_ord_toType μ
  have : Nonempty I := Cardinal.mk_ne_zero_iff.mp
    (hI.trans_ne (aleph0_pos.trans_le (W.eligible_infinite μ hμ)).ne')
  have hb : #PEmpty.{u + 1} < μ := by
    rw [mk_eq_zero]
    exact aleph0_pos.trans_le (W.eligible_infinite μ hμ)
  let Y := N.pres hμ I hI
  obtain ⟨f, hf, _⟩ := (W.diagram_iso X Y _ _ hb).mp (W.diagram_empty X Y)
  obtain ⟨σ, hσ⟩ := ((arr _ _ f).mp (W.structural_iso X Y f hf)).2
  obtain ⟨τ, hτ⟩ := hfix hμ I hI
  exact ⟨σ.trans τ, fun i => (hσ i).1.symm.trans (hτ (σ i)).1⟩

private theorem package_of_padded {fs : W.template.FiniteSupport}
    (core : IsWorkingPackageCore W) (N : General.NaturalPresentation W fs (fun I _ => IsPadded I)) :
    IsWorkingPackage W := by
  apply isWorkingPackage_of_core core
  refine ⟨⟨fs⟩, fs, fun hμ I _ _ _ hI => N.pres hμ I hI,
    fun hμ I _ _ _ hI => N.e hμ I hI, fun hμ I _ _ _ hI => N.e_edge hμ I hI,
    fun hμ hν I J _ _ _ _ _ _ hI hJ f => N.arrow hμ hν I J f hI hJ, ?_,
    fun hμ hν I J _ _ _ _ _ _ hI hJ => N.natural hμ hν I J hI hJ⟩
  intro μ hμ X
  let I := μ.ord.ToType
  have hI : #I = μ := Cardinal.mk_ord_toType μ
  have : Nonempty I := Cardinal.mk_ne_zero_iff.mp
    (hI.trans_ne (aleph0_pos.trans_le (W.eligible_infinite μ hμ)).ne')
  have hb : #PEmpty.{u + 1} < μ := by
    rw [mk_eq_zero]
    exact aleph0_pos.trans_le (W.eligible_infinite μ hμ)
  obtain ⟨f, hf, _⟩ := (W.diagram_iso _ X _ _ hb).mp (W.diagram_empty (N.pres hμ I hI) X)
  exact ⟨I, inferInstance, inferInstance, inferInstance, hI, f, hf⟩

/-- Realize invariant labelled data by nullary terms, without changing objects, arrows,
diagrams or levels. Fix a well-ordered prefix at the least eligible level; each term for
a distinguished entry there uses only fixed positions. The prefix inclusion carries those
entries *onto* the data in every padded presentation. Equal entries may have distinct labels. -/
theorem DistinguishedData.exists_fixedPrefix (DD : DistinguishedData W)
    (hw : IsWorkingPackage W)
    (pres : ∀ {μ ν} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
      (X : W.Object μ hμ) (Y : W.Object ν hν) (f : SystemArrow K S (W.asSystem hμ X)
        (W.asSystem hν Y)), W.permitted X Y f → DD.Preserves (X := X) (Y := Y) f)
    (inj : ∀ {μ} {hμ : μ ∈ W.eligible} (X : W.Object μ hμ), Function.Injective (DD.lab X)) :
    ∃ (J : Type u) (_ : LinearOrder J) (_ : Nonempty J),
      let F := W.template.withFixedSupport J
      IsWorkingPackage (W.withTemplate F) ∧ DDFixedPres (W.withTemplate F) (DD.withTemplate F) := by
  classical
  obtain ⟨fs, ⟨N⟩⟩ := General.general_presentationData_F W hw
  let κ := sInf W.eligible
  obtain ⟨θ, _, hθ⟩ := W.eligible_unbounded 0
  have hκ : κ ∈ W.eligible := csInf_mem (⟨θ, hθ⟩ : W.eligible.Nonempty)
  let J := κ.ord.ToType
  have hJ : #J = κ := Cardinal.mk_ord_toType κ
  have infJ := hJ.symm ▸ W.eligible_infinite κ hκ
  have : Nonempty J := Cardinal.mk_ne_zero_iff.mp (aleph0_pos.trans_le infJ).ne'
  let F := W.template.withFixedSupport J
  let W' := W.withTemplate F
  let fs' := fs.withFixedSupport J
  have sz {μ} (hμ : μ ∈ W.eligible) (I : Type u) (hI : #I = μ) : #(J ⊕ₗ I) = μ := by
    change #(J ⊕ I) = μ
    rw [mk_sum, lift_id, lift_id, hJ, hI]
    exact Cardinal.add_eq_right (W.eligible_infinite μ hμ) (csInf_le (OrderBot.bddBelow _) hμ)
  let pad (I : Type u) [LinearOrder I] [Fact (IsPadded I)] : Fact (IsPadded (J ⊕ₗ I)) := by
    by_cases h : #I ≤ #J
    · refine ⟨General.isPadded_of_embedding (ret_padded J) (sumLexEmbedLeftIncl J I) ?_⟩
      change #(J ⊕ I) = #J
      simpa only [mk_sum, lift_id] using (Cardinal.add_eq_left infJ h : #J + #I = #J)
    · refine ⟨General.isPadded_of_embedding (Fact.out : IsPadded I)
        (OrderEmbedding.ofStrictMono (fun i : I => Sum.inrₗ i) Sum.Lex.inr_strictMono) ?_⟩
      change #(J ⊕ I) = #I
      simpa only [mk_sum, lift_id] using Cardinal.add_eq_right (infJ.trans (le_of_not_ge h))
        (le_of_not_ge h)
  let N' : General.NaturalPresentation W' fs' (fun I _ => IsPadded I) :=
    { adm_mono := N.adm_mono
      adm_padded := N.adm_padded
      pres := fun hμ I _ _ _ hI => N.pres hμ (J ⊕ₗ I) (sz hμ I hI)
      e := fun hμ I _ _ _ hI => N.e hμ (J ⊕ₗ I) (sz hμ I hI)
      e_edge := fun hμ I _ _ _ hI => N.e_edge hμ (J ⊕ₗ I) (sz hμ I hI)
      arrow := fun hμ hν I I' _ _ _ _ _ _ f hI hI' =>
        N.arrow hμ hν (J ⊕ₗ I) (J ⊕ₗ I') (sumLexEmbedRight f) (sz hμ I hI) (sz hν I' hI')
      natural := by
        intro μ ν hμ hν I I' _ _ _ _ _ _ hI hI' α hα hα' v t U hU ρ
        let q (i : α) : SupportTerm (SplitLabel (fs.Lab (v i)) (fs.arity (v i)) J)
            SplitLabel.arity' U :=
          ⟨(t i).label, fun k => ⟨(t i).pos k, hU i k⟩, (t i).increasing.codRestrict _⟩
        let s (i : α) : SupportTerm (General.SigLab fs) (General.sigArity fs) (J ⊕ₗ U) :=
          ⟨⟨v i, (q i).unsplit.label⟩, (q i).unsplit.pos, (q i).unsplit.increasing⟩
        let g := OrderEmbedding.subtype (· ∈ U)
        have d := N.natDiag_transfer s hμ hν (J ⊕ₗ I) (J ⊕ₗ I') (sz hμ I hI)
          (sz hν I' hI') hα hα' (sumLexEmbedRight g) (sumLexEmbedRight ρ)
        apply (congrArg₂ (W.DiagramEq _ _) ?_ ?_).mp d
        · funext i
          apply congrArg (Sigma.mk (v i))
          apply congrArg (N.e hμ _ _ _)
          apply congrArg (fs.realize _)
          exact SupportTerm.ext_of_label_eq rfl fun k =>
            congrFun (sumLexEmbedRight_splitPos g (q i).label (q i).pos) k
        · funext i
          apply congrArg (Sigma.mk (v i))
          apply congrArg (N.e hν _ _ _)
          apply congrArg (fs.realize _)
          exact SupportTerm.ext_of_label_eq rfl fun k =>
            congrFun (sumLexEmbedRight_splitPos ρ (q i).label (q i).pos) k }
  refine ⟨J, inferInstance, inferInstance,
    package_of_padded (W.isWorkingPackageCore_withTemplate F hw.core) N', ?_⟩
  let X := N.pres hκ J hJ
  let v (i : DD.idx X) := (DD.dat X i).1
  have rep (i : DD.idx X) : ∃ t : SupportTerm (fs.Lab (v i)) (fs.arity (v i)) J,
      N.e hκ J hJ (v i) (fs.realize _ t) = (DD.dat X i).2 := by
    obtain ⟨x, hx⟩ := (N.e hκ J hJ (v i)).surjective (DD.dat X i).2
    obtain ⟨t, rfl⟩ := fs.realize_surjective (v i) x
    exact ⟨t, hx⟩
  choose t ht using rep
  let lab (i : DD.idx X) : SplitLabel (fs.Lab (v i)) (fs.arity (v i)) J :=
    ⟨(t i).label, fs.arity _ (t i).label, le_rfl, (t i).pos, (t i).increasing⟩
  let ft : FixedTerms fs' := ⟨DD.idx X, v, lab, fun i => Nat.sub_self _⟩
  refine ⟨fs', N', ft, DD.lab X, inj X, ?_⟩
  intro μ hμ I _ _ _ hI
  obtain ⟨f, hf, action⟩ := N.arrow hκ hμ J (J ⊕ₗ I) (sumLexEmbedLeftIncl J I) hJ (sz hμ I hI)
  obtain ⟨σ, hσ⟩ := pres X _ f hf
  refine ⟨σ.symm, ?_⟩
  intro j
  let i := σ.symm j
  obtain ⟨hl, hd⟩ := hσ i
  rw [show σ i = j from σ.apply_symm_apply j] at hl hd
  refine ⟨hl, hd.symm.trans ?_⟩
  apply congrArg (Sigma.mk (v i))
  change f.onVertex (v i) (DD.dat X i).2 = N.e hμ _ _ _ (fs.realize _ _)
  rw [← ht i, action, fs.realize_map]
  apply congrArg (N.e hμ _ _ _)
  apply congrArg (fs.realize _)
  refine SupportTerm.ext_of_label_eq ?_ ?_
  · rfl
  intro k
  change (sumLexEmbedLeftIncl J I) ((t i).pos k) = splitPos (lab i) _ k
  simp only [splitPos, show k.val < (lab i).k from k.isLt, dite_true]
  rfl

end AEC
