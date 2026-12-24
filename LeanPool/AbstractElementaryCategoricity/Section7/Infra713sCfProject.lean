/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra613sTrans
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sExist
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra69sExistsSeq
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72DifferingTest
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedCongr

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: the actual free evaluations of a finite sublist: a selection of coordinates of a tied free
  lift is the tied free lift of the selected coordinates
- excerpt: aec.tex 3075 "The finite projections of a free lift are the free lifts of the finite
  projections, by Proposition 6.12."; aec.tex 3077 "Each finite sublist of the fixed mark is a
  finite tuple. Its actual free evaluations at the proper stages persist at the union by local
  character and transitivity."
- proof: let `r` be a tied free lift of the selection (`infra_610s_exist`, Theorem 6.10). If `r`
  and the selection of `qB` differed, a bounded test `Y ⊆ B` would separate them
  (`infra_72_differing_test`, Theorem 6.6). A long approximation sequence of the whole `p`
  (`infra_69s_exists_seq`, Lemma 6.9) with a move `Y₀` of `Y` (`infra_610s_ta_move`) restricts
  along the selection to an approximation sequence of the selection
  (`ApproximationSequence.subtuple_uniform`); both lifts answer `Y` as `p` on `Y₀`, a
  contradiction. Then the answers of `r` transfer (`infra_79s_diagramEq_of_sameGalois`).
- note: any-scheme port of `infra_713_tiedFree_reindex` (single model,
  `AEC/Section7/TiedFreeProject.lean`), at one level. Piece of `infra_713s_cont_finite` (the stage
  hypotheses of Definition 7.7, read on a finite sublist).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The restriction of an approximation sequence along an injective coordinate selection
(any scheme; the single-model form is `ApproximationSequence.project`). -/
def infra713sSeqProject {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {p : TupleOver K S W hμ A} (seq : ApproximationSequence p)
    {ι : Type u} (ρ : ι → p.idx) (hρ : Function.Injective ρ) :
    ApproximationSequence (p.reindex ρ) where
  τ := seq.τ
  κIndex := seq.κIndex
  family i j := seq.family i (ρ j)
  concat_bounded := by
    refine lt_of_le_of_lt ?_ seq.concat_bounded
    exact Cardinal.mk_le_of_injective
      (f := fun x : seq.κIndex × ι => (x.1, ρ x.2))
      (by
        intro a b h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (hρ h.2))
  few_exceptions := fun Z hZ => seq.subtuple_uniform ρ hρ Z hZ

/-- **Finite projections of tied free lifts (any scheme, one level).** -/
theorem infra_713s_cf_project {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
        (_hf : W.permitted (X := A) (Y := B) f)
        (p : TupleOver K S W hμ A) (qB : TupleOver K S W hμ B) (eB : p.idx ≃ qB.idx),
        p.ν = μ → #p.idx < μ → qB.ν = μ →
        General.IsTiedFree f p qB eB →
        ∀ {ι : Type u} (ρ : ι → p.idx), Function.Injective ρ →
          General.IsTiedFree f (p.reindex ρ) (qB.reindex (fun j => eB (ρ j)))
            (Equiv.refl ι) := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T1, h1, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  obtain ⟨T2, h2, Hex⟩ := infra_610s_exist W hW T5 hT5
  refine ⟨(tail.T ∩ T1) ∩ T2, (tail.subclass.inter h1).inter h2, ?_⟩
  rintro μ ⟨⟨hμT, hμ1⟩, hμ2⟩ hμ A B f hf p qB eB hpν hidx hqBν hT ι ρ hρ
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hιμ : #ι < μ := (Cardinal.mk_le_of_injective hρ).trans_lt hidx
  set q' := qB.reindex (fun j => eB (ρ j)) with hq'
  have hq'ν : q'.ν = μ := hqBν
  obtain ⟨r, er, hrν, -, hTrM⟩ := Hex μ μ hμ2 hμ2 hμ hμ le_rfl f hf (p.reindex ρ) hpν hιμ
  have hTr : General.IsTiedFree f (p.reindex ρ) r er := hTrM
  have hS : SameGaloisType r q' er.symm (Equiv.refl ι).symm := by
    by_contra hneq
    obtain ⟨β, Y, hβ, hnot⟩ := infra_72_differing_test hW tail hμT r q' er.symm
      (Equiv.refl ι).symm hrν hq'ν hιμ hneq
    apply hnot
    have hτ0 : tail.g (max (#ι) ℵ₀) < μ :=
      (tail.mem hμT).2.2 _ (le_max_right _ _) (max_lt hιμ hμ0)
    obtain ⟨seq, hlo, hlong, -, -⟩ := Hseq μ hμ1 hμ p hpν hidx _ hτ0
    have hβτ : #β ≤ seq.τ := hβ.trans hlo
    have hβμ : #β < μ := hβ.trans_lt hτ0
    obtain ⟨Y0, hmv⟩ := infra_610s_ta_move hW f hf le_rfl seq Y hβμ
    have d1 := hT seq Y Y0 hlong hβτ hβμ hmv
    have d1' : W.DiagramEq (X := p.host) (Y := qB.host)
        (typeJoint (p := p.reindex ρ) Y0)
        (General.infra612Anchored (Equiv.refl ι) q'.incl q'.val Y) :=
      infra_613s_diagramEq_of_eq (WorkingScheme.diagramEq_precomp p.host qB.host _ _
        (jointReindex (β := β) ρ) (jointReindex_injective ρ hρ) d1)
        (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)
    let seqR := infra713sSeqProject seq ρ hρ
    have hmvR : General.infra73IsMove f seqR Y Y0 := fun i =>
      infra_613s_diagramEq_of_eq (WorkingScheme.diagramEq_precomp A B _ _
        (jointReindex (β := β) ρ) (jointReindex_injective ρ hρ) (hmv i))
        (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)
    have d2 := hTr seqR Y Y0 hlong hβτ hβμ hmvR
    have d := W.diagram_trans r.host p.host qB.host _ _ _
      (W.diagram_symm p.host r.host _ _ d2) d1'
    exact infra_613s_diagramEq_of_eq d (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)
  intro seq' γ Z Z0 hlong hγ hγμ hmv
  have dL := hTr seq' Z Z0 hlong hγ hγμ hmv
  have hsum : #(ι ⊕ γ) < μ := by
    simp only [mk_sum, lift_id]
    exact add_lt_of_lt hμ0.le hιμ hγμ
  have hsr : #(ι ⊕ γ) < r.ν := by rw [hrν]; exact hsum
  have hsq : #(ι ⊕ γ) < q'.ν := by rw [hq'ν]; exact hsum
  have dS := infra_79s_diagramEq_of_sameGalois hS Z hsr hsq
  have dS' : W.DiagramEq (X := r.host) (Y := q'.host)
      (General.infra612Anchored er r.incl r.val Z)
      (General.infra612Anchored (Equiv.refl ι) q'.incl q'.val Z) :=
    infra_613s_diagramEq_of_eq dS (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)
  exact W.diagram_trans _ r.host q'.host _ _ _ dL dS'

end
end AEC
