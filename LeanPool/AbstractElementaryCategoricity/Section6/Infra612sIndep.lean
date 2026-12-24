/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.ProductTiedScheme
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra69sExistsSeq
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72DifferingTest

/-!
- result: Proposition 6.12 (products of bounded types), arbitrary working scheme
- step: independence of choices: the actual `μ`-types of any two products agree
- excerpt: aec.tex 2733 "The joint type of (x, y) over A, denoted p ⊗ q, is independent of all
  choices."; 2664 (Cor 6.7) "Types of tuples of length less than ν over A obtained in a larger
  object are actual ν-types"
- proof: for a bounded test list `Y` in `A` take a long Lemma 6.9 sequence for `q`
  (`infra_69s_exists_seq`) and a move `Z₀` of `(x₁, Y)` along `x₁` (`infra_612s_move`); since `x₁`,
  `x₂` both realize `p`, `Z₀` is a move of `(x₂, Y)` too; tied freeness gives both `(y_k, x_k, Y)`
  the type of `q` on `Z₀`, and Theorem 6.6 (`infra_72_differing_test`) closes. Joints above `µ`
  enter through their level-`µ` copies.
- note: any-scheme port of the single-model `infra_612_tied_indep_copies`
  (`AEC/Section6/ProductTied.lean`, clause of `proposition_6_12`); arities `< μ` (bounded at the
  smallest level, 2733), as in `general_theorem_6_10_scheme`. Piece of
  `general_proposition_6_12_scheme`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Independence core (any scheme).** Joints `j₁, j₂` at the level `μ` of `A`; realizations `x_k`
of `p` and tied free lifts `y_k` of `q` at any eligible levels; each `j_k` agrees with `(x_k, y_k)`
on
every bounded test list from `A`. Then `j₁` and `j₂` have one Galois type (port of
`infra_612_tied_indep_core`). -/
theorem infra_612s_indep_core {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hμT : μ ∈ tail.T)
    (Hseq : ∀ {A : W.Object μ hμ} (q : TupleOver K S W hμ A),
        q.ν = μ → #q.idx < μ → ∀ lam, lam < μ →
        ∃ seq : ApproximationSequence q,
          lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < μ ∧ seq.τ = max lam ℵ₀)
    {A : W.Object μ hμ}
    (p q : TupleOver K S W hμ A)
    (hνq : q.ν = μ) (hpμ : #p.idx < μ) (hqμ : #q.idx < μ)
    (j₁ j₂ : TupleOver K S W hμ A)
    (e₁ : p.idx ⊕ q.idx ≃ j₁.idx) (e₂ : p.idx ⊕ q.idx ≃ j₂.idx)
    (x₁ x₂ : TupleOver K S W hμ A)
    (ex₁ : p.idx ≃ x₁.idx) (ex₂ : p.idx ≃ x₂.idx)
    (hS₁ : SameGaloisType p x₁ ex₁ (Equiv.refl x₁.idx))
    (hS₂ : SameGaloisType p x₂ ex₂ (Equiv.refl x₂.idx))
    (y₁ : TupleOver K S W x₁.hν x₁.host)
    (y₂ : TupleOver K S W x₂.hν x₂.host)
    (ey₁ : q.idx ≃ y₁.idx) (ey₂ : q.idx ≃ y₂.idx)
    (hT₁ : General.IsTiedFreeMixed x₁.incl q y₁ ey₁)
    (hT₂ : General.IsTiedFreeMixed x₂.incl q y₂ ey₂)
    (hD₁ : ∀ {β : Type u} (Y : β → Occurrence K S (W.asSystem hμ A)),
      #β < μ → W.DiagramEq (X := j₁.host) (Y := (x₁.join y₁).host)
        (alignJoint e₁.symm (typeJoint (p := j₁) Y))
        (alignJoint (Equiv.sumCongr ex₁ ey₁).symm (typeJoint (p := x₁.join y₁) Y)))
    (hD₂ : ∀ {β : Type u} (Y : β → Occurrence K S (W.asSystem hμ A)),
      #β < μ → W.DiagramEq (X := j₂.host) (Y := (x₂.join y₂).host)
        (alignJoint e₂.symm (typeJoint (p := j₂) Y))
        (alignJoint (Equiv.sumCongr ex₂ ey₂).symm (typeJoint (p := x₂.join y₂) Y)))
    (hj₁ : j₁.ν = μ) (hj₂ : j₂.ν = μ) :
    SameGaloisType j₁ j₂ e₁.symm e₂.symm := by
  classical
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hpqμ : #(p.idx ⊕ q.idx) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hμ0.le hpμ hqμ
  have hS'₁ : SameGaloisType p x₁ (Equiv.refl p.idx) ex₁.symm := by
    have h := infra_612s_sameGalois_trans_equiv hS₁ ex₁.symm
    rwa [Equiv.self_trans_symm, Equiv.refl_trans] at h
  have hS'₂ : SameGaloisType p x₂ (Equiv.refl p.idx) ex₂.symm := by
    have h := infra_612s_sameGalois_trans_equiv hS₂ ex₂.symm
    rwa [Equiv.self_trans_symm, Equiv.refl_trans] at h
  by_contra hneq
  obtain ⟨β, Y, hβ, hnot⟩ :=
    infra_72_differing_test hW tail hμT j₁ j₂ e₁.symm e₂.symm hj₁ hj₂ hpqμ hneq
  apply hnot
  have hβμ : #β < μ :=
    hβ.trans_lt ((tail.mem hμT).2.2 _ (le_max_right _ _) (max_lt hpqμ hμ0))
  have hpβμ : #(p.idx ⊕ β) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hμ0.le hpμ hβμ
  have hqβμ : #(q.idx ⊕ β) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hμ0.le hqμ hβμ
  obtain ⟨seq, hτlo, hlong, -, -⟩ := Hseq q hνq hqμ _ hpβμ
  let W₁ : p.idx ⊕ β → Occurrence K S (W.asSystem x₁.hν x₁.host) :=
    fun t => typeJoint (p := x₁) Y (Equiv.sumCongr ex₁ (Equiv.refl β) t)
  let W₂ : p.idx ⊕ β → Occurrence K S (W.asSystem x₂.hν x₂.host) :=
    fun t => typeJoint (p := x₂) Y (Equiv.sumCongr ex₂ (Equiv.refl β) t)
  obtain ⟨Z0, hZ0⟩ := infra_612s_move hW x₁.incl x₁.incl_arrow seq W₁ hpβμ
  have hmove₂ : General.infra78IsMoveMixed x₂.incl seq W₂ Z0 := by
    intro i
    let Z' : q.idx ⊕ β → Occurrence K S (W.asSystem hμ A) :=
      Sum.elim (seq.family i) Y
    have D₁ := infra_612s_dEq_of_sameGalois hS'₁ Z' hpμ hqβμ
    have D₂ := infra_612s_dEq_of_sameGalois hS'₂ Z' hpμ hqβμ
    have M := W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ D₁) D₂
    have M' := infra_79s_dEq_transport M (infra612sSwap3 q.idx p.idx β)
      (xs' := seqJoint (fun j => (⟨(seq.family i j).1,
        x₁.incl.onVertex (seq.family i j).1 (seq.family i j).2⟩ :
          Occurrence K S (W.asSystem x₁.hν x₁.host))) W₁)
      (ys' := seqJoint (fun j => (⟨(seq.family i j).1,
        x₂.incl.onVertex (seq.family i j).1 (seq.family i j).2⟩ :
          Occurrence K S (W.asSystem x₂.hν x₂.host))) W₂)
      (by rintro (j | k | b) <;> rfl) (by rintro (j | k | b) <;> rfl)
    exact W.diagram_trans _ _ _ _ _ _ (hZ0 i) M'
  have T₁ := hT₁ seq W₁ Z0 hlong hτlo hpβμ hZ0
  have T₂ := hT₂ seq W₂ Z0 hlong hτlo hpβμ hmove₂
  have N := W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ T₁) T₂
  have G := infra_79s_dEq_transport N (infra612sSwap3' p.idx q.idx β)
    (xs' := alignJoint (Equiv.sumCongr ex₁ ey₁).symm (typeJoint (p := x₁.join y₁) Y))
    (ys' := alignJoint (Equiv.sumCongr ex₂ ey₂).symm (typeJoint (p := x₂.join y₂) Y))
    (by rintro ((k | j) | b) <;> rfl) (by rintro ((k | j) | b) <;> rfl)
  exact W.diagram_trans _ _ _ _ _ _ (hD₁ Y hβμ)
    (W.diagram_trans _ _ _ _ _ _ G (W.diagram_symm _ _ _ _ (hD₂ Y hβμ)))

/-- **Proposition 6.12 (any scheme): independence of choices: the actual `μ`-types of any two
  products agree.** -/
theorem infra_612s_indep {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
        (p q : TupleOver K S W hμ A), p.ν = μ → q.ν = μ → #p.idx < μ → #q.idx < μ →
        (∀ (j₁ j₂ : TupleOver K S W hμ A) (e₁ : p.idx ⊕ q.idx ≃ j₁.idx)
          (e₂ : p.idx ⊕ q.idx ≃ j₂.idx),
          General.IsProductTied p q j₁ e₁ → General.IsProductTied p q j₂ e₂ →
          ∀ (j'₁ j'₂ : TupleOver K S W hμ A) (r₁ : j'₁.idx ≃ j₁.idx) (r₂ : j'₂.idx ≃ j₂.idx),
            SameGaloisType j₁ j'₁ (Equiv.refl j₁.idx) r₁ →
            SameGaloisType j₂ j'₂ (Equiv.refl j₂.idx) r₂ → j'₁.ν = μ → j'₂.ν = μ →
            SameGaloisType j'₁ j'₂ (r₁.trans e₁.symm) (r₂.trans e₂.symm)) := by
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T1, h1, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  refine ⟨tail.T ∩ T1, tail.subclass.inter h1, ?_⟩
  rintro μ ⟨hμT, hμ1⟩ hμ A p q hp hq hpμ hqμ j₁ j₂ e₁ e₂ h₁ h₂ j'₁ j'₂ r₁ r₂ hR₁ hR₂ hj'₁ hj'₂
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hpqμ : #(p.idx ⊕ q.idx) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hμ0.le hpμ hqμ
  obtain ⟨x₁, ex₁, hS₁, y₁, ey₁, hT₁, hJ₁⟩ := h₁
  obtain ⟨x₂, ex₂, hS₂, y₂, ey₂, hT₂, hJ₂⟩ := h₂
  have hJ'₁ : SameGaloisType j₁ (x₁.join y₁) e₁.symm (Equiv.sumCongr ex₁ ey₁).symm := by
    have h := infra_612s_sameGalois_trans_equiv hJ₁ (Equiv.sumCongr ex₁ ey₁).symm
    rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] at h
    exact h
  have hJ'₂ : SameGaloisType j₂ (x₂.join y₂) e₂.symm (Equiv.sumCongr ex₂ ey₂).symm := by
    have h := infra_612s_sameGalois_trans_equiv hJ₂ (Equiv.sumCongr ex₂ ey₂).symm
    rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] at h
    exact h
  have hR'₁ : SameGaloisType j₁ j'₁ e₁.symm (r₁.trans e₁.symm) :=
    infra_612s_sameGalois_trans_equiv hR₁ e₁.symm
  have hR'₂ : SameGaloisType j₂ j'₂ e₂.symm (r₂.trans e₂.symm) :=
    infra_612s_sameGalois_trans_equiv hR₂ e₂.symm
  refine infra_612s_indep_core hW tail hμT (fun q hq hqμ lam hlam =>
    Hseq μ hμ1 hμ q hq hqμ lam hlam)
    p q hq hpμ hqμ j'₁ j'₂ (r₁.trans e₁.symm).symm (r₂.trans e₂.symm).symm x₁ x₂
    ex₁ ex₂ hS₁ hS₂ y₁ y₂ ey₁ ey₂ hT₁ hT₂ ?_ ?_ hj'₁ hj'₂
  · intro β Y hβ
    rw [Equiv.symm_symm]
    exact W.diagram_trans _ _ _ _ _ _
      (W.diagram_symm _ _ _ _ (infra_612s_dEq_of_sameGalois hR'₁ Y hpqμ hβ))
      (infra_612s_dEq_of_sameGalois hJ'₁ Y hpqμ hβ)
  · intro β Y hβ
    rw [Equiv.symm_symm]
    exact W.diagram_trans _ _ _ _ _ _
      (W.diagram_symm _ _ _ _ (infra_612s_dEq_of_sameGalois hR'₂ Y hpqμ hβ))
      (infra_612s_dEq_of_sameGalois hJ'₂ Y hpqμ hβ)

end
end AEC
