/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sCfProject

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: the mixed-level reading of the finite projections: a selection of coordinates of a tied
  free lift from level `ν` to a larger level `μ` is the tied free lift of the selected coordinates
- excerpt: aec.tex 3075 "The finite projections of a free lift are the free lifts of the finite
  projections, by Proposition 6.12. They are therefore the required products of the lifted marginal
  types. Applying witnessed uniqueness at the receiving base proves the first assertion, including
  its mixed-level interpretation."
- proof: as `infra_713s_cf_project`, with the bounded test taken at the receiving level `μ`
  (`infra_72_differing_test`), its size below the base level `ν` (closure of `ν`), and the move of
  the test into the base taken across levels (`infra_610s_ta_move`, `ν ≤ μ`).
- note: interpretation (not a repair): the mixed-level form of `infra_713s_cf_project`, used by
  `infra_713s_cont_whole` (Definition 7.7 lifts a type at `μ` to a chain at a larger level `μ'`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Finite projections of tied free lifts (any scheme, mixed levels `ν ≤ μ`).** -/
theorem infra_713s_cf_project_mixed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν μ, ν ∈ T → μ ∈ T → ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible), ν ≤ μ →
      ∀ {A : W.Object ν hν} {B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
        (_hf : W.permitted (X := A) (Y := B) f)
        (p : TupleOver K S W hν A) (qB : TupleOver K S W hμ B) (eB : p.idx ≃ qB.idx),
        p.ν = ν → #p.idx < ν → qB.ν = μ →
        General.IsTiedFreeMixed f p qB eB →
        ∀ {ι : Type u} (ρ : ι → p.idx), Function.Injective ρ →
          General.IsTiedFreeMixed f (p.reindex ρ) (qB.reindex (fun j => eB (ρ j)))
            (Equiv.refl ι) := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T1, h1, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  obtain ⟨T2, h2, Hex⟩ := infra_610s_exist W hW T5 hT5
  refine ⟨(tail.T ∩ T1) ∩ T2, (tail.subclass.inter h1).inter h2, ?_⟩
  rintro ν μ ⟨⟨hνT, hν1⟩, hν2⟩ ⟨⟨hμT, hμ1⟩, hμ2⟩ hν hμ hνμ A B f hf p qB eB hpν hidx hqBν hT ι ρ hρ
  have hν0 : ℵ₀ < ν := (tail.mem hνT).2.1
  have hιν : #ι < ν := (Cardinal.mk_le_of_injective hρ).trans_lt hidx
  have hιμ : #ι < μ := hιν.trans_le hνμ
  set q' := qB.reindex (fun j => eB (ρ j)) with hq'
  have hq'ν : q'.ν = μ := hqBν
  obtain ⟨r, er, hrν, -, hTr⟩ := Hex ν μ hν2 hμ2 hν hμ hνμ f hf (p.reindex ρ) hpν hιν
  have hS : SameGaloisType r q' er.symm (Equiv.refl ι).symm := by
    by_contra hneq
    obtain ⟨β, Y, hβ, hnot⟩ := infra_72_differing_test hW tail hμT r q' er.symm
      (Equiv.refl ι).symm hrν hq'ν hιμ hneq
    apply hnot
    -- the test is small at the base level `ν`
    have hτ0 : tail.g (max (#ι) ℵ₀) < ν :=
      (tail.mem hνT).2.2 _ (le_max_right _ _) (max_lt hιν hν0)
    obtain ⟨seq, hlo, hlong, -, -⟩ := Hseq ν hν1 hν p hpν hidx _ hτ0
    have hβτ : #β ≤ seq.τ := hβ.trans hlo
    have hβν : #β < ν := hβ.trans_lt hτ0
    obtain ⟨Y0, hmv⟩ := infra_610s_ta_move hW f hf hνμ seq Y hβν
    have d1 := hT seq Y Y0 hlong hβτ hβν hmv
    have d1' : W.DiagramEq (X := p.host) (Y := qB.host)
        (typeJoint (p := p.reindex ρ) Y0)
        (General.infra612Anchored (Equiv.refl ι) q'.incl q'.val Y) :=
      infra_613s_diagramEq_of_eq (WorkingScheme.diagramEq_precomp p.host qB.host _ _
        (jointReindex (β := β) ρ) (jointReindex_injective ρ hρ) d1)
        (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)
    let seqR := infra713sSeqProject seq ρ hρ
    have hmvR : General.infra78IsMoveMixed f seqR Y Y0 := fun i =>
      infra_613s_diagramEq_of_eq (WorkingScheme.diagramEq_precomp A B _ _
        (jointReindex (β := β) ρ) (jointReindex_injective ρ hρ) (hmv i))
        (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)
    have d2 := hTr seqR Y Y0 hlong hβτ hβν hmvR
    have d := W.diagram_trans r.host p.host qB.host _ _ _
      (W.diagram_symm p.host r.host _ _ d2) d1'
    exact infra_613s_diagramEq_of_eq d (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)
  intro seq' γ Z Z0 hlong hγ hγν hmv
  have dL := hTr seq' Z Z0 hlong hγ hγν hmv
  have hsum : #(ι ⊕ γ) < μ := by
    simp only [mk_sum, lift_id]
    exact add_lt_of_lt (hν0.le.trans hνμ) hιμ (hγν.trans_le hνμ)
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
