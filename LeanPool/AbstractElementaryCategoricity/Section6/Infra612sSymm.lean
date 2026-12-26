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
public import LeanPool.AbstractElementaryCategoricity.Section7.ClosureLevelT

/-!
- result: Proposition 6.12 (products of bounded types), arbitrary working scheme
- step: symmetry, for the actual `μ`-types
- excerpt: aec.tex 2733 "Binary products are symmetric, with the indicated permutation of
  coordinates."
- proof: the English array argument `D(aᵢ, bⱼ, Z)`: Lemma 6.9 sequences `a` for `p` (length `κ`)
  and `b` for `q` (length `λ > κ`), shortened to regular length below `µ`; realizing `x` then `y`
  agrees with the array entries off few columns and, in each, few rows; the reverse order off few
  rows and, in each, few columns; a common good entry and Theorem 6.6 (`infra_72_differing_test`)
  close.
- note: any-scheme port of the single-model `infra_612_tied_symm_copies`
  (`AEC/Section6/ProductTied.lean`, clause of `proposition_6_12`); arities `< μ` (bounded at the
  smallest level, 2733), as in `general_theorem_6_10_scheme`. Piece of
  `general_proposition_6_12_scheme`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A Lemma 6.9 sequence of size at least `t`, shortened to the regular length `τ⁺ < µ`
(any scheme; port of `infra_612_exists_seq_small`; tail levels are strong limits). -/
theorem infra_612s_exists_seq_small {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hμT : μ ∈ tail.T)
    (Hseq : ∀ {A : W.Object μ hμ} (q : TupleOver K S W hμ A),
        q.ν = μ → #q.idx < μ → ∀ lam, lam < μ →
        ∃ seq : ApproximationSequence q,
          lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < μ ∧ seq.τ = max lam ℵ₀)
    {A : W.Object μ hμ} (p : TupleOver K S W hμ A)
    (hνμ : p.ν = μ) (hidx : #p.idx < μ) {t : Cardinal.{u}} (ht : t < μ) :
    ∃ seq : ApproximationSequence p, t ≤ seq.τ ∧ seq.τ < μ ∧ seq.τ + ℵ₀ < #seq.κIndex ∧
      #seq.κIndex < μ := by
  obtain ⟨seq0, hlo, hlong0, hτμ0, hτeq⟩ := Hseq p hνμ hidx t ht
  have hPel : μ ∈ tail.C.P.eligible := testingClosed_mem_eligible tail.C tail.g (tail.mem hμT)
  have hτinf : ℵ₀ ≤ seq0.τ := hτeq ▸ le_max_right _ _
  let κ : Cardinal.{u} := Order.succ seq0.τ
  have hκle : κ ≤ #seq0.κIndex :=
    Order.succ_le_of_lt ((le_self_add).trans_lt hlong0)
  have hκμ : κ < μ :=
    (Order.succ_le_of_lt (cantor seq0.τ)).trans_lt
      (hPel.1.working.strongLimit.isStrongPrelimit hτμ0)
  obtain ⟨T0, hT0⟩ := Cardinal.le_mk_iff_exists_set.mp hκle
  let seq : ApproximationSequence p :=
    { τ := seq0.τ
      κIndex := ↥T0
      family := fun s => seq0.family s.val
      concat_bounded := by
        refine lt_of_le_of_lt ?_ seq0.concat_bounded
        refine Cardinal.mk_le_of_injective (f := fun x : ↥T0 × p.idx => (x.1.val, x.2)) ?_
        rintro ⟨a, b⟩ ⟨c, d⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Subtype.ext h.1) h.2
      few_exceptions := fun {β} Z hZ => by
        refine le_trans ?_ (seq0.few_exceptions Z hZ)
        refine Cardinal.mk_le_of_injective (f := fun s => ⟨s.val.val, s.property⟩) ?_
        intro s₁ s₂ hs
        have h := congrArg Subtype.val hs
        exact Subtype.ext (Subtype.ext h) }
  refine ⟨seq, hlo, hτμ0, ?_, ?_⟩
  · change seq0.τ + ℵ₀ < #(↥T0)
    rw [hT0, Cardinal.add_eq_left hτinf hτinf]
    exact Order.lt_succ seq0.τ
  · change #(↥T0) < μ
    rw [hT0]
    exact hκμ

theorem infra_612s_symm_core
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hμT : μ ∈ tail.T)
    (Hseq : ∀ {A : W.Object μ hμ} (q : TupleOver K S W hμ A),
        q.ν = μ → #q.idx < μ → ∀ lam, lam < μ →
        ∃ seq : ApproximationSequence q,
          lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < μ ∧ seq.τ = max lam ℵ₀)
    {A : W.Object μ hμ}
    (p q : TupleOver K S W hμ A)
    (hνp : p.ν = μ) (hνq : q.ν = μ) (hpμ : #p.idx < μ) (hqμ : #q.idx < μ)
    (j₁ j₂ : TupleOver K S W hμ A)
    (e₁ : p.idx ⊕ q.idx ≃ j₁.idx) (e₂ : q.idx ⊕ p.idx ≃ j₂.idx)
    (x₁ x₂ : TupleOver K S W hμ A)
    (ex₁ : p.idx ≃ x₁.idx) (ex₂ : q.idx ≃ x₂.idx)
    (hS₁ : SameGaloisType p x₁ ex₁ (Equiv.refl x₁.idx))
    (hS₂ : SameGaloisType q x₂ ex₂ (Equiv.refl x₂.idx))
    (y₁ : TupleOver K S W x₁.hν x₁.host)
    (y₂ : TupleOver K S W x₂.hν x₂.host)
    (ey₁ : q.idx ≃ y₁.idx) (ey₂ : p.idx ≃ y₂.idx)
    (hT₁ : General.IsTiedFreeMixed x₁.incl q y₁ ey₁) (hT₂ : General.IsTiedFreeMixed x₂.incl p y₂
      ey₂)
    (hD₁ : ∀ {β : Type u} (Y : β → Occurrence K S (W.asSystem hμ A)),
      #β < μ → W.DiagramEq (X := j₁.host) (Y := (x₁.join y₁).host)
        (alignJoint e₁.symm (typeJoint (p := j₁) Y))
        (alignJoint (Equiv.sumCongr ex₁ ey₁).symm (typeJoint (p := x₁.join y₁) Y)))
    (hD₂ : ∀ {β : Type u} (Y : β → Occurrence K S (W.asSystem hμ A)),
      #β < μ → W.DiagramEq (X := j₂.host) (Y := (x₂.join y₂).host)
        (alignJoint e₂.symm (typeJoint (p := j₂) Y))
        (alignJoint (Equiv.sumCongr ex₂ ey₂).symm (typeJoint (p := x₂.join y₂) Y)))
    (hj₁ : j₁.ν = μ) (hj₂ : j₂.ν = μ) :
    SameGaloisType j₁ j₂ e₁.symm (e₂.symm.trans (Equiv.sumComm _ _)) := by
  classical
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hpqμ : #(p.idx ⊕ q.idx) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hμ0.le hpμ hqμ
  have hqpμ : #(q.idx ⊕ p.idx) < μ :=
    (Cardinal.mk_congr (Equiv.sumComm _ _)).symm.trans_lt hpqμ
  have hS'₁ : SameGaloisType p x₁ (Equiv.refl p.idx) ex₁.symm := by
    have h := infra_612s_sameGalois_trans_equiv hS₁ ex₁.symm
    rwa [Equiv.self_trans_symm, Equiv.refl_trans] at h
  have hS'₂ : SameGaloisType q x₂ (Equiv.refl q.idx) ex₂.symm := by
    have h := infra_612s_sameGalois_trans_equiv hS₂ ex₂.symm
    rwa [Equiv.self_trans_symm, Equiv.refl_trans] at h
  by_contra hneq
  obtain ⟨β, Y, hβ, hnot⟩ :=
    infra_72_differing_test hW tail hμT j₁ j₂ e₁.symm
      (e₂.symm.trans (Equiv.sumComm _ _)) hj₁ hj₂ hpqμ hneq
  apply hnot
  have hβμ : #β < μ :=
    hβ.trans_lt ((tail.mem hμT).2.2 _ (le_max_right _ _) (max_lt hpqμ hμ0))
  have hpβμ : #(p.idx ⊕ β) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (hμ0.le) hpμ hβμ
  have hqβμ : #(q.idx ⊕ β) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (hμ0.le) hqμ hβμ
  have hallμ : #((p.idx ⊕ q.idx) ⊕ β) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (hμ0.le) hpqμ hβμ
  have hpβle : #(p.idx ⊕ β) ≤ #((p.idx ⊕ q.idx) ⊕ β) :=
    Cardinal.mk_le_of_injective (f := Sum.map Sum.inl id)
      (Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩)
  have hqβle : #(q.idx ⊕ β) ≤ #((p.idx ⊕ q.idx) ⊕ β) :=
    Cardinal.mk_le_of_injective (f := Sum.map Sum.inr id)
      (Sum.map_injective.mpr ⟨Sum.inr_injective, Function.injective_id⟩)
  -- the two sequences: `a` for `p`, then a longer `b` for `q`
  obtain ⟨a, haτ, -, halong, haμ⟩ :=
    infra_612s_exists_seq_small tail hμT Hseq p hνp hpμ hallμ
  obtain ⟨b, hbτ, -, hblong, -⟩ :=
    infra_612s_exists_seq_small tail hμT Hseq q hνq hqμ
      (max_lt (hpβle.trans_lt hallμ) haμ)
  set E : Cardinal.{u} := a.τ + aleph0 with hEdef
  have hEinf : aleph0 ≤ E := le_add_left le_rfl
  have hpβa : #(p.idx ⊕ β) ≤ a.τ := hpβle.trans haτ
  have hqβa : #(q.idx ⊕ β) ≤ a.τ := hqβle.trans haτ
  have hpβb : #(p.idx ⊕ β) ≤ b.τ := (le_max_left _ _).trans hbτ
  have haκb : #a.κIndex ≤ b.τ := (le_max_right _ _).trans hbτ
  have hEa : E < #a.κIndex := halong
  have hainf : aleph0 ≤ #a.κIndex := hEinf.trans hEa.le
  have hab : #a.κIndex < #b.κIndex := (haκb.trans le_self_add).trans_lt hblong
  -- product 1: `x₁ ⊨ p`, `y₁` the tied free lift of `q`, moved over `b`
  let W₁ : p.idx ⊕ β → Occurrence K S (W.asSystem x₁.hν x₁.host) :=
    fun t => typeJoint (p := x₁) Y (Equiv.sumCongr ex₁ (Equiv.refl β) t)
  obtain ⟨Z0, hZ0⟩ :=
    infra_612s_move hW x₁.incl x₁.incl_arrow b W₁ hpβμ
  have T₁ := hT₁ b W₁ Z0 hblong hpβb hpβμ hZ0
  -- product 2: `x₂ ⊨ q`, `y₂` the tied free lift of `p`, moved over `a`
  let W₂ : q.idx ⊕ β → Occurrence K S (W.asSystem x₂.hν x₂.host) :=
    fun t => typeJoint (p := x₂) Y (Equiv.sumCongr ex₂ (Equiv.refl β) t)
  obtain ⟨Z0', hZ0'⟩ :=
    infra_612s_move hW x₂.incl x₂.incl_arrow a W₂ hqβμ
  have T₂ := hT₂ a W₂ Z0' halong hqβa hqβμ hZ0'
  -- exceptional sets
  let badCol : Set b.κIndex := {j | ¬ W.DiagramEq (X := q.host) (Y := A)
    (typeJoint (p := q) Z0) (seqJoint (b.family j) Z0)}
  let badRow1 : b.κIndex → Set a.κIndex := fun j => {i | ¬ W.DiagramEq (X := p.host)
    (Y := A) (typeJoint (p := p) (Sum.elim (b.family j) Y))
    (seqJoint (a.family i) (Sum.elim (b.family j) Y))}
  let badRow2 : Set a.κIndex := {i | ¬ W.DiagramEq (X := p.host) (Y := A)
    (typeJoint (p := p) Z0') (seqJoint (a.family i) Z0')}
  let badCol2 : a.κIndex → Set b.κIndex := fun i => {j | ¬ W.DiagramEq (X := q.host)
    (Y := A) (typeJoint (p := q) (Sum.elim (a.family i) Y))
    (seqJoint (b.family j) (Sum.elim (a.family i) Y))}
  have hbadCol : #badCol ≤ E :=
    (b.few_exceptions Z0 hpβb).trans (add_le_add hpβa le_rfl)
  have hbadRow1 : ∀ j, #(badRow1 j) ≤ E := fun j =>
    (a.few_exceptions (Sum.elim (b.family j) Y) hqβa).trans (add_le_add hqβa le_rfl)
  have hbadRow2 : #badRow2 ≤ E :=
    (a.few_exceptions Z0' hqβa).trans (add_le_add hqβa le_rfl)
  have hbadCol2 : ∀ i, #(badCol2 i) ≤ E := fun i =>
    (b.few_exceptions (Sum.elim (a.family i) Y) hpβb).trans (add_le_add hpβa le_rfl)
  -- a good column
  obtain ⟨j, hj⟩ : ∃ j, j ∉ badCol ∪ ⋃ i, badCol2 i := by
    by_contra hall
    push Not at hall
    have hU : #(⋃ i, badCol2 i) ≤ #a.κIndex := by
      refine (Cardinal.mk_iUnion_le _).trans ?_
      calc #a.κIndex * ⨆ i, #(badCol2 i) ≤ #a.κIndex * #a.κIndex :=
            mul_le_mul' le_rfl (ciSup_le' fun i => (hbadCol2 i).trans hEa.le)
        _ = #a.κIndex := Cardinal.mul_eq_self hainf
    have h1 : #b.κIndex ≤ #a.κIndex :=
      calc #b.κIndex = #(Set.univ : Set b.κIndex) := Cardinal.mk_univ.symm
        _ ≤ #(badCol ∪ ⋃ i, badCol2 i : Set b.κIndex) :=
            Cardinal.mk_le_mk_of_subset fun j _ => hall j
        _ ≤ #badCol + #(⋃ i, badCol2 i) := Cardinal.mk_union_le _ _
        _ ≤ #a.κIndex + #a.κIndex := add_le_add (hbadCol.trans hEa.le) hU
        _ = #a.κIndex := Cardinal.add_eq_self hainf
    exact absurd hab (not_lt.2 h1)
  -- a good row
  obtain ⟨i, hi⟩ : ∃ i, i ∉ badRow1 j ∪ badRow2 := by
    by_contra hall
    push Not at hall
    have h1 : #a.κIndex ≤ E :=
      calc #a.κIndex = #(Set.univ : Set a.κIndex) := Cardinal.mk_univ.symm
        _ ≤ #(badRow1 j ∪ badRow2 : Set a.κIndex) :=
            Cardinal.mk_le_mk_of_subset fun i _ => hall i
        _ ≤ #(badRow1 j) + #badRow2 := Cardinal.mk_union_le _ _
        _ ≤ E + E := add_le_add (hbadRow1 j) hbadRow2
        _ = E := Cardinal.add_eq_self hEinf
    exact absurd hEa (not_lt.2 h1)
  have hjc : j ∉ badCol := fun h => hj (Or.inl h)
  have hjc2 : j ∉ badCol2 i := fun h => hj (Or.inr (Set.mem_iUnion.2 ⟨i, h⟩))
  have hir1 : i ∉ badRow1 j := fun h => hi (Or.inl h)
  have hir2 : i ∉ badRow2 := fun h => hi (Or.inr h)
  have Fj : W.DiagramEq (X := q.host) (Y := A)
      (typeJoint (p := q) Z0) (seqJoint (b.family j) Z0) := not_not.1 hjc
  have Gij : W.DiagramEq (X := p.host) (Y := A)
      (typeJoint (p := p) (Sum.elim (b.family j) Y))
      (seqJoint (a.family i) (Sum.elim (b.family j) Y)) := not_not.1 hir1
  have Fi : W.DiagramEq (X := p.host) (Y := A)
      (typeJoint (p := p) Z0') (seqJoint (a.family i) Z0') := not_not.1 hir2
  have Gji : W.DiagramEq (X := q.host) (Y := A)
      (typeJoint (p := q) (Sum.elim (a.family i) Y))
      (seqJoint (b.family j) (Sum.elim (a.family i) Y)) := not_not.1 hjc2
  -- chain 1: `(y₁, x₁, Y)` agrees with the entry `D(aᵢ, bⱼ, Y)`
  have C1 := W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ T₁)
    (W.diagram_trans _ _ _ _ _ _ Fj (hZ0 j))
  have D₁ := infra_612s_dEq_of_sameGalois hS'₁ (Sum.elim (b.family j) Y) hpμ hqβμ
  have C1' := infra_79s_dEq_transport C1 (infra612sSwap3 p.idx q.idx β)
    (xs' := fun s => General.infra612Anchored ey₁ y₁.incl y₁.val W₁ (infra612sSwap3 p.idx
      q.idx β s))
    (ys' := alignJoint ex₁.symm (typeJoint (p := x₁) (Sum.elim (b.family j) Y)))
    (fun _ => rfl) (by rintro (k | l | c) <;> rfl)
  have G1' := infra_79s_dEq_transport Gij (Equiv.refl _)
    (xs' := alignJoint (Equiv.refl p.idx) (typeJoint (p := p) (Sum.elim (b.family j) Y)))
    (ys' := seqJoint (a.family i) (Sum.elim (b.family j) Y))
    (by rintro (k | l | c) <;> rfl) (fun _ => rfl)
  have fin1 := W.diagram_trans _ _ _ _ _ _ C1'
    (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ D₁) G1')
  -- chain 2: `(y₂, x₂, Y)` agrees with the same entry, read as `D(bⱼ, aᵢ, Y)`
  have C2 := W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ T₂)
    (W.diagram_trans _ _ _ _ _ _ Fi (hZ0' i))
  have D₂ := infra_612s_dEq_of_sameGalois hS'₂ (Sum.elim (a.family i) Y) hqμ hpβμ
  have C2' := infra_79s_dEq_transport C2 (infra612sSwap3 q.idx p.idx β)
    (xs' := fun s => General.infra612Anchored ey₂ y₂.incl y₂.val W₂ (infra612sSwap3 q.idx
      p.idx β s))
    (ys' := alignJoint ex₂.symm (typeJoint (p := x₂) (Sum.elim (a.family i) Y)))
    (fun _ => rfl) (by rintro (k | l | c) <;> rfl)
  have G2' := infra_79s_dEq_transport Gji (Equiv.refl _)
    (xs' := alignJoint (Equiv.refl q.idx) (typeJoint (p := q) (Sum.elim (a.family i) Y)))
    (ys' := seqJoint (b.family j) (Sum.elim (a.family i) Y))
    (by rintro (k | l | c) <;> rfl) (fun _ => rfl)
  have fin2 := W.diagram_trans _ _ _ _ _ _ C2'
    (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ D₂) G2')
  -- compare in the coordinates `q ⊕ (p ⊕ β)`
  have fin1' := infra_79s_dEq_transport fin1 (infra612sSwap3 q.idx p.idx β)
    (xs' := General.infra612Anchored ey₁ y₁.incl y₁.val W₁)
    (ys' := seqJoint (b.family j) (Sum.elim (a.family i) Y))
    (by rintro (k | l | c) <;> rfl) (by rintro (k | l | c) <;> rfl)
  have H := W.diagram_trans _ _ _ _ _ _ fin1' (W.diagram_symm _ _ _ _ fin2)
  have H' := infra_79s_dEq_transport H (infra612sSwap3' p.idx q.idx β)
    (xs' := alignJoint (Equiv.sumCongr ex₁ ey₁).symm (typeJoint (p := x₁.join y₁) Y))
    (ys' := fun t => alignJoint (Equiv.sumCongr ex₂ ey₂).symm (typeJoint (p := x₂.join y₂) Y)
      (Equiv.sumCongr (Equiv.sumComm p.idx q.idx) (Equiv.refl β) t))
    (by rintro ((k | l) | c) <;> rfl) (by rintro ((k | l) | c) <;> rfl)
  have DJ₁ := hD₁ Y hβμ
  have DJ₂ := hD₂ Y hβμ
  have DJ₂' := infra_79s_dEq_transport (W.diagram_symm _ _ _ _ DJ₂)
    (Equiv.sumCongr (Equiv.sumComm p.idx q.idx) (Equiv.refl β))
    (xs' := fun t => alignJoint (Equiv.sumCongr ex₂ ey₂).symm (typeJoint (p := x₂.join y₂) Y)
      (Equiv.sumCongr (Equiv.sumComm p.idx q.idx) (Equiv.refl β) t))
    (ys' := alignJoint (e₂.symm.trans (Equiv.sumComm _ _)) (typeJoint (p := j₂) Y))
    (fun _ => rfl) (by rintro ((k | l) | c) <;> rfl)
  exact W.diagram_trans _ _ _ _ _ _ DJ₁
    (W.diagram_trans _ _ _ _ _ _ H' DJ₂')


/-- **Symmetry of `p ⊗ q` for the actual `μ`-types (any scheme; port of
`infra_612_tied_symm_copies`).** Joints at any eligible levels; their level-`μ` copies have one
Galois type up to the coordinate swap. -/
theorem infra_612s_symm_copies
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hμT : μ ∈ tail.T)
    (Hseq : ∀ {A : W.Object μ hμ} (q : TupleOver K S W hμ A),
        q.ν = μ → #q.idx < μ → ∀ lam, lam < μ →
        ∃ seq : ApproximationSequence q,
          lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < μ ∧ seq.τ = max lam ℵ₀)
    {A : W.Object μ hμ}
    (p q : TupleOver K S W hμ A)
    (hνp : p.ν = μ) (hνq : q.ν = μ) (hpμ : #p.idx < μ) (hqμ : #q.idx < μ)
    (j₁ j₂ : TupleOver K S W hμ A)
    (e₁ : p.idx ⊕ q.idx ≃ j₁.idx) (e₂ : q.idx ⊕ p.idx ≃ j₂.idx)
    (h₁ : General.IsProductTied p q j₁ e₁) (h₂ : General.IsProductTied q p j₂ e₂)
    (j'₁ j'₂ : TupleOver K S W hμ A)
    (r₁ : j'₁.idx ≃ j₁.idx) (r₂ : j'₂.idx ≃ j₂.idx)
    (hR₁ : SameGaloisType j₁ j'₁ (Equiv.refl j₁.idx) r₁)
    (hR₂ : SameGaloisType j₂ j'₂ (Equiv.refl j₂.idx) r₂)
    (hj'₁ : j'₁.ν = μ) (hj'₂ : j'₂.ν = μ) :
    SameGaloisType j'₁ j'₂ (r₁.trans e₁.symm)
      ((r₂.trans e₂.symm).trans (Equiv.sumComm _ _)) := by
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hpqμ : #(p.idx ⊕ q.idx) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hμ0.le hpμ hqμ
  have hqpμ : #(q.idx ⊕ p.idx) < μ :=
    (Cardinal.mk_congr (Equiv.sumComm _ _)).symm.trans_lt hpqμ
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
  have h := infra_612s_symm_core hW tail hμT Hseq p q hνp hνq hpμ hqμ j'₁ j'₂
    (r₁.trans e₁.symm).symm (r₂.trans e₂.symm).symm x₁ x₂
    ex₁ ex₂ hS₁ hS₂ y₁ y₂ ey₁ ey₂ hT₁ hT₂ ?_ ?_ hj'₁ hj'₂
  · simpa [Equiv.symm_symm] using h
  · intro β Y hβ
    rw [Equiv.symm_symm]
    exact W.diagram_trans _ _ _ _ _ _
      (W.diagram_symm _ _ _ _ (infra_612s_dEq_of_sameGalois hR'₁ Y hpqμ hβ))
      (infra_612s_dEq_of_sameGalois hJ'₁ Y hpqμ hβ)
  · intro β Y hβ
    rw [Equiv.symm_symm]
    exact W.diagram_trans _ _ _ _ _ _
      (W.diagram_symm _ _ _ _ (infra_612s_dEq_of_sameGalois hR'₂ Y hqpμ hβ))
      (infra_612s_dEq_of_sameGalois hJ'₂ Y hqpμ hβ)

/-- **Proposition 6.12 (any scheme): symmetry, for the actual `μ`-types.** -/
theorem infra_612s_symm {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
        (p q : TupleOver K S W hμ A), p.ν = μ → q.ν = μ → #p.idx < μ → #q.idx < μ →
        (∀ (j₁ j₂ : TupleOver K S W hμ A) (e₁ : p.idx ⊕ q.idx ≃ j₁.idx)
          (e₂ : q.idx ⊕ p.idx ≃ j₂.idx),
          General.IsProductTied p q j₁ e₁ → General.IsProductTied q p j₂ e₂ →
          ∀ (j'₁ j'₂ : TupleOver K S W hμ A) (r₁ : j'₁.idx ≃ j₁.idx) (r₂ : j'₂.idx ≃ j₂.idx),
            SameGaloisType j₁ j'₁ (Equiv.refl j₁.idx) r₁ →
            SameGaloisType j₂ j'₂ (Equiv.refl j₂.idx) r₂ → j'₁.ν = μ → j'₂.ν = μ →
            SameGaloisType j'₁ j'₂ (r₁.trans e₁.symm)
              ((r₂.trans e₂.symm).trans (Equiv.sumComm _ _))) := by
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T1, h1, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  refine ⟨tail.T ∩ T1, tail.subclass.inter h1, ?_⟩
  rintro μ ⟨hμT, hμ1⟩ hμ A p q hp hq hpμ hqμ j₁ j₂ e₁ e₂ h₁ h₂ j'₁ j'₂ r₁ r₂ hR₁ hR₂ hj'₁ hj'₂
  exact infra_612s_symm_copies hW tail hμT
    (fun q hq hqμ lam hlam => Hseq μ hμ1 hμ q hq hqμ lam hlam) p q hp hq hpμ hqμ
    j₁ j₂ e₁ e₂ h₁ h₂ j'₁ j'₂ r₁ r₂ hR₁ hR₂ hj'₁ hj'₂

end
end AEC
