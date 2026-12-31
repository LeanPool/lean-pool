/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.ProductTiedScheme
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra612sIndep
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sExist
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sMoveMixed
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra69sExistsSeq
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72DifferingTest

/-!
- result: Proposition 6.12 (products of bounded types), arbitrary working scheme
- step: base change `(p ⊗ q)^B = p_B ⊗ q^B`, across eligible levels
- excerpt: aec.tex 2733 "Furthermore (p ⊗ q)^B = p_B ⊗ q^B. These assertions hold across eligible
  levels when all originating arities and uniform testing costs are bounded at the smallest level."
- proof: Lemma 6.9 sequences `a` for `p`, `b` for `q` (pushed to `B` along the free lifts,
  `infra612sPushSeq`) and `K` for `p ⊗ q`; a test list `Y` in `B` is moved into `A` over all
  three (`infra_610s_move_mixed`); both sides are an entry of the array `D(aᵢ, bⱼ, ·)`
  (`infra_612s_product_entry` over `A` and over `B`), Theorem 6.6 closes; copies of free lifts and
  of products are free lifts and products.
- note: any-scheme port of the single-model `infra_612_tied_base_change_copies`
  (`AEC/Section6/ProductTied.lean`, clause of `proposition_6_12`); arities `< μ` (bounded at the
  smallest level, 2733), as in `general_theorem_6_10_scheme`. Piece of
  `general_proposition_6_12_scheme`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Restricting a diagram equality along an injective reindexing (any scheme). -/
theorem infra_612s_comp {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν} {α γ : Type u}
    {xs : α → Occurrence K S (W.asSystem hμ X)}
    {ys : α → Occurrence K S (W.asSystem hν Y)}
    (h : W.DiagramEq (X := X) (Y := Y) xs ys) (ι : γ → α) (hι : Function.Injective ι) :
    W.DiagramEq (X := X) (Y := Y) (fun c => xs (ι c)) (fun c => ys (ι c)) :=
  WorkingScheme.diagramEq_precomp X Y xs ys ι hι h

/-- `infra_612s_comp` with pointwise identifications. -/
theorem infra_612s_dEq_comp {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν} {α γ : Type u}
    {xs : α → Occurrence K S (W.asSystem hμ X)}
    {ys : α → Occurrence K S (W.asSystem hν Y)}
    (h : W.DiagramEq (X := X) (Y := Y) xs ys) (ι : γ → α) (hι : Function.Injective ι)
    {xs' : γ → Occurrence K S (W.asSystem hμ X)}
    {ys' : γ → Occurrence K S (W.asSystem hν Y)}
    (hx : ∀ c, xs' c = xs (ι c)) (hy : ∀ c, ys' c = ys (ι c)) :
    W.DiagramEq (X := X) (Y := Y) xs' ys' :=
  infra_613s_diagramEq_of_eq (infra_612s_comp h ι hι) (fun c => (hx c).symm)
    (fun c => (hy c).symm)

/-- A Lemma 6.9 sequence of size at least `t` below `µ` (the shape of `infra_78_exists_seq_ge`). -/
theorem infra_612s_exists_seq_ge {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (Hseq : ∀ {A : W.Object μ hμ} (q : TupleOver K S W hμ A),
        q.ν = μ → #q.idx < μ → ∀ lam, lam < μ →
        ∃ seq : ApproximationSequence q,
          lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < μ ∧ seq.τ = max lam ℵ₀)
    {A : W.Object μ hμ} (p : TupleOver K S W hμ A) (hνp : p.ν = μ) (hpμ : #p.idx < μ)
    {t : Cardinal.{u}} (ht : t < μ) :
    ∃ seq : ApproximationSequence p, t ≤ seq.τ ∧ seq.τ < μ ∧ seq.τ + ℵ₀ < #seq.κIndex := by
  obtain ⟨s, h1, h2, h3, -⟩ := Hseq p hνp hpμ t ht
  exact ⟨s, h1, h3, h2⟩

/-- Transfer an approximation sequence along a system arrow to the new base. -/
noncomputable def infra612sPushSeq
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    (hW : IsWorkingPackage W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) (hνμ : ν ≤ μ)
    (q : TupleOver K S W hν A)
    (qB : TupleOver K S W hμ B) (eQ : q.idx ≃ qB.idx)
    (hQ : General.IsTiedFreeMixed f q qB eQ) (b : ApproximationSequence q)
    (hb : b.τ + ℵ₀ < #b.κIndex) (hbν : b.τ < ν) : ApproximationSequence qB where
  τ := b.τ
  κIndex := b.κIndex
  family := fun j k => ⟨(b.family j (eQ.symm k)).1,
    f.onVertex (b.family j (eQ.symm k)).1 (b.family j (eQ.symm k)).2⟩
  concat_bounded := by
    rw [← Cardinal.mk_congr (Equiv.prodCongr (Equiv.refl b.κIndex) eQ)]
    exact b.concat_bounded.trans_le hνμ
  few_exceptions := fun {ι} Wl hWl => by
    classical
    obtain ⟨W0, hW0⟩ := infra_612s_move hW f hf b Wl (hWl.trans_lt hbν)
    have ht := hQ b Wl W0 hb hWl (hWl.trans_lt hbν) hW0
    refine le_trans ?_ (b.few_exceptions W0 hWl)
    refine Cardinal.mk_le_of_injective (f := fun j => ⟨j.val, fun hgood => j.property ?_⟩)
      (by
        intro j₁ j₂ hj
        apply Subtype.ext
        have := congrArg Subtype.val hj
        exact this)
    have e3 := W.diagram_trans _ _ _ _ _ _
      (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ ht) hgood) (hW0 j.val)
    refine infra_79s_dEq_transport e3 (Equiv.sumCongr eQ.symm (Equiv.refl ι)) ?_ ?_
    · rintro (k | c)
      · simp [typeJoint, General.infra612Anchored]
      · rfl
    · rintro (k | c) <;> rfl

theorem infra_612s_product_entry
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {ν : Cardinal.{u}} {hν : ν ∈ W.eligible}
    {A : W.Object ν hν}
    (p q : TupleOver K S W hν A)
    (x : TupleOver K S W hν A) (ex : p.idx ≃ x.idx)
    (hS : SameGaloisType p x ex (Equiv.refl x.idx))
    (y : TupleOver K S W x.hν x.host) (ey : q.idx ≃ y.idx)
    (hT : General.IsTiedFreeMixed x.incl q y ey)
    (a : ApproximationSequence p) (b : ApproximationSequence q)
    {β : Type u} (Y : β → Occurrence K S (W.asSystem hν A))
    (hpν : #p.idx < ν) (hpβν : #(p.idx ⊕ β) < ν) (hqβν : #(q.idx ⊕ β) < ν)
    (hpβb : #(p.idx ⊕ β) ≤ b.τ) (hblong : b.τ + ℵ₀ < #b.κIndex) :
    ∃ C : Set b.κIndex, #C ≤ #(p.idx ⊕ β) + ℵ₀ ∧ ∀ j, j ∉ C → ∀ i,
      W.DiagramEq (X := p.host) (Y := A)
        (typeJoint (p := p) (Sum.elim (b.family j) Y))
        (seqJoint (a.family i) (Sum.elim (b.family j) Y)) →
      W.DiagramEq (X := y.host) (Y := A)
        (alignJoint (Equiv.sumCongr ex ey).symm (typeJoint (p := x.join y) Y))
        (fun t => seqJoint (a.family i) (Sum.elim (b.family j) Y) (Equiv.sumAssoc _ _ _ t)) := by
  classical
  have hS' : SameGaloisType p x (Equiv.refl p.idx) ex.symm := by
    have h := infra_612s_sameGalois_trans_equiv hS ex.symm
    rwa [Equiv.self_trans_symm, Equiv.refl_trans] at h
  let Wq : p.idx ⊕ β → Occurrence K S (W.asSystem x.hν x.host) :=
    fun t => typeJoint (p := x) Y (Equiv.sumCongr ex (Equiv.refl β) t)
  obtain ⟨Z0, hZ0⟩ :=
    infra_612s_move hW x.incl x.incl_arrow b Wq hpβν
  have T := hT b Wq Z0 hblong hpβb hpβν hZ0
  refine ⟨{j | ¬ W.DiagramEq (X := q.host) (Y := A)
    (typeJoint (p := q) Z0) (seqJoint (b.family j) Z0)}, b.few_exceptions Z0 hpβb, ?_⟩
  intro j hj i Gij
  have Fj : W.DiagramEq (X := q.host) (Y := A)
      (typeJoint (p := q) Z0) (seqJoint (b.family j) Z0) := not_not.1 hj
  have C1 := W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ T)
    (W.diagram_trans _ _ _ _ _ _ Fj (hZ0 j))
  have D₁ := infra_612s_dEq_of_sameGalois hS' (Sum.elim (b.family j) Y) hpν hqβν
  have C1' := infra_79s_dEq_transport C1 (infra612sSwap3 p.idx q.idx β)
    (xs' := fun s => General.infra612Anchored ey y.incl y.val Wq (infra612sSwap3 p.idx q.idx
      β s))
    (ys' := alignJoint ex.symm (typeJoint (p := x) (Sum.elim (b.family j) Y)))
    (fun _ => rfl) (by rintro (k | l | c) <;> rfl)
  have G1' := infra_79s_dEq_transport Gij (Equiv.refl _)
    (xs' := alignJoint (Equiv.refl p.idx) (typeJoint (p := p) (Sum.elim (b.family j) Y)))
    (ys' := seqJoint (a.family i) (Sum.elim (b.family j) Y))
    (by rintro (k | l | c) <;> rfl) (fun _ => rfl)
  have fin1 := W.diagram_trans _ _ _ _ _ _ C1'
    (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ D₁) G1')
  exact infra_79s_dEq_transport fin1 (Equiv.sumAssoc p.idx q.idx β)
    (by rintro ((k | l) | c) <;> rfl) (fun _ => rfl)


/-- **Base change `(p ⊗ q)^B = p_B ⊗ q^B`, joints at their base levels (proved).** For
`f : A → B` from the level `μ` of `A` to a closed level `μ' ≥ μ`, a tied product `joint` of
`p, q` over `A` with `joint` at `μ`, tied free lifts `pB, qB, jB` along `f`, and a tied product
`jB'` of `pB, qB` over `B`, with `jB, jB'` at `μ'`: `jB` and `jB'` have one Galois type.
English proof (Proposition 6.12, formula (4)): sequences `a` for `p`, `b` for `q` (pushed to
`B` by `infra612sPushSeq`) and `K` for `p ⊗ q`; a test list `Y` in `B` is moved into `A` over
all three; both sides are an entry of the array `D(aᵢ, bⱼ, ·)` (`infra_612s_product_entry` over
`A` and over `B`), identified by the move. Theorem 6.6 testing at `μ'` closes. -/
theorem infra_612s_base_change_level_joints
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
    {μ' : Cardinal.{u}} (hμ' : μ' ∈ W.eligible) (hμ'T : μ' ∈ tail.T) (hμμ' : μ ≤ μ')
    (B : W.Object μ' hμ')
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ' B))
    (hf : W.permitted (X := A) (Y := B) f)
    (joint : TupleOver K S W hμ A) (e : p.idx ⊕ q.idx ≃ joint.idx)
    (pB qB jB jB' : TupleOver K S W hμ' B)
    (eP : p.idx ≃ pB.idx) (eQ : q.idx ≃ qB.idx) (eJ : joint.idx ≃ jB.idx)
    (e' : pB.idx ⊕ qB.idx ≃ jB'.idx)
    (hprod : General.IsProductTied p q joint e)
    (hP : General.IsTiedFreeMixed f p pB eP) (hQ : General.IsTiedFreeMixed f q qB eQ)
    (hJ : General.IsTiedFreeMixed f joint jB eJ)
    (hprodB : General.IsProductTied pB qB jB' e')
    (hjν : joint.ν = μ) (hjB : jB.ν = μ') (hjB' : jB'.ν = μ') :
    SameGaloisType jB jB' (eJ.symm.trans e.symm)
      (e'.symm.trans (Equiv.sumCongr eP.symm eQ.symm)) := by
  classical
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hpqμ : #(p.idx ⊕ q.idx) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hμ0.le hpμ hqμ
  have hjμ : #joint.idx < μ := (Cardinal.mk_congr e).symm.trans_lt hpqμ
  have hpqBμ' : #(pB.idx ⊕ qB.idx) < μ' :=
    (Cardinal.mk_congr (Equiv.sumCongr eP eQ)).symm.trans_lt (hpqμ.trans_le hμμ')
  obtain ⟨x, ex, hS, y, ey, hT, hJ0⟩ := hprod
  obtain ⟨xB, exB, hSB, yB, eyB, hTB, hJB0⟩ := hprodB
  have hJ' : SameGaloisType joint (x.join y) e.symm (Equiv.sumCongr ex ey).symm := by
    have h := infra_612s_sameGalois_trans_equiv hJ0 (Equiv.sumCongr ex ey).symm
    rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] at h
    exact h
  have hJB' : SameGaloisType jB' (xB.join yB) e'.symm (Equiv.sumCongr exB eyB).symm := by
    have h := infra_612s_sameGalois_trans_equiv hJB0 (Equiv.sumCongr exB eyB).symm
    rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] at h
    exact h
  by_contra hneq
  obtain ⟨β, Y, hβ, hnot⟩ :=
    infra_72_differing_test hW tail hμ'T jB jB' (eJ.symm.trans e.symm)
      (e'.symm.trans (Equiv.sumCongr eP.symm eQ.symm)) hjB hjB' (hpqμ.trans_le hμμ') hneq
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
  have hpBβ : #(pB.idx ⊕ β) = #(p.idx ⊕ β) :=
    (Cardinal.mk_congr (Equiv.sumCongr eP (Equiv.refl β))).symm
  have hqBβ : #(qB.idx ⊕ β) = #(q.idx ⊕ β) :=
    (Cardinal.mk_congr (Equiv.sumCongr eQ (Equiv.refl β))).symm
  have hpBμ' : #pB.idx < μ' := (Cardinal.mk_congr eP).symm.trans_lt (hpμ.trans_le hμμ')
  -- the three sequences in `A`
  obtain ⟨a, haτ, haτμ, halong⟩ :=
    infra_612s_exists_seq_ge Hseq p hνp hpμ hallμ
  obtain ⟨b, hbτ, hbτμ, hblong⟩ :=
    infra_612s_exists_seq_ge Hseq q hνq hqμ hallμ
  obtain ⟨Kq, hKτ, -, hKlong⟩ :=
    infra_612s_exists_seq_ge Hseq joint hjν hjμ hβμ
  -- move the test list `Y` into `A` over all three sequences at once
  let xs : ((a.κIndex × p.idx) ⊕ (b.κIndex × q.idx)) ⊕ (Kq.κIndex × joint.idx) →
      Occurrence K S (W.asSystem hμ A) :=
    Sum.elim (Sum.elim (fun ij => a.family ij.1 ij.2) (fun ij => b.family ij.1 ij.2))
      (fun ij => Kq.family ij.1 ij.2)
  have hxs : #(((a.κIndex × p.idx) ⊕ (b.κIndex × q.idx)) ⊕ (Kq.κIndex × joint.idx)) < μ := by
    rw [Cardinal.mk_sum, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (hμ0.le)
      (Cardinal.add_lt_of_lt (hμ0.le) a.concat_bounded b.concat_bounded)
      Kq.concat_bounded
  obtain ⟨Y0, hY0⟩ := infra_610s_move_mixed hW f hf hμμ' xs Y hxs hβμ
  have hKmove : General.infra78IsMoveMixed f Kq Y Y0 := fun k => by
    have h := infra_612s_comp hY0 (fun t : joint.idx ⊕ β => match t with
      | Sum.inl l => Sum.inl (Sum.inr (k, l))
      | Sum.inr c => Sum.inr c) (by rintro (l | c) (l' | c') h <;> simp_all)
    exact infra_613s_diagramEq_of_eq h (by rintro (l | c) <;> rfl) (by rintro (l | c) <;> rfl)
  -- left side: `jB` is the free lift of `p ⊗ q`
  have LJ := hJ Kq Y Y0 hKlong hKτ hβμ hKmove
  have L1 := infra_79s_dEq_transport LJ (Equiv.sumCongr e (Equiv.refl β))
    (xs' := alignJoint e.symm (typeJoint (p := joint) Y0))
    (ys' := alignJoint (eJ.symm.trans e.symm) (typeJoint (p := jB) Y))
    (by rintro (s | c) <;> rfl) (by rintro (s | c) <;> rfl)
  have DJ := infra_612s_dEq_of_sameGalois hJ' Y0 hpqμ hβμ
  -- the pushed sequences in `B`
  let aB := infra612sPushSeq hW f hf hμμ' p pB eP hP a halong haτμ
  let bB := infra612sPushSeq hW f hf hμμ' q qB eQ hQ b hblong hbτμ
  obtain ⟨CA, hCA, hEA⟩ := infra_612s_product_entry hW p q x ex hS y ey hT a b Y0 hpμ hpβμ hqβμ
    (hpβle.trans hbτ) hblong
  obtain ⟨CB, hCB, hEB⟩ := infra_612s_product_entry hW pB qB xB exB hSB yB eyB hTB aB bB Y hpBμ'
    (hpBβ ▸ hpβμ.trans_le hμμ') (hqBβ ▸ hqβμ.trans_le hμμ')
    (hpBβ ▸ hpβle.trans hbτ) hblong
  set E : Cardinal.{u} := #((p.idx ⊕ q.idx) ⊕ β) + aleph0 with hEdef
  have hEinf : aleph0 ≤ E := le_add_self
  have hEb : E < #b.κIndex := (add_le_add hbτ le_rfl).trans_lt hblong
  have hEa : E < #a.κIndex := (add_le_add haτ le_rfl).trans_lt halong
  obtain ⟨j, hjA, hjB⟩ := infra_78_exists_outside_two CA CB hEinf
    (hCA.trans (add_le_add hpβle le_rfl)) (hCB.trans (by rw [hpBβ]; exact add_le_add hpβle le_rfl))
    hEb
  obtain ⟨i, hiA, hiB⟩ := infra_78_exists_outside_two
    {i | ¬ W.DiagramEq (X := p.host) (Y := A)
      (typeJoint (p := p) (Sum.elim (b.family j) Y0))
      (seqJoint (a.family i) (Sum.elim (b.family j) Y0))}
    {i | ¬ W.DiagramEq (X := pB.host) (Y := B)
      (typeJoint (p := pB) (Sum.elim (bB.family j) Y))
      (seqJoint (aB.family i) (Sum.elim (bB.family j) Y))} hEinf
    ((a.few_exceptions _ (hqβle.trans haτ)).trans (add_le_add hqβle le_rfl))
    ((aB.few_exceptions _ (hqBβ ▸ hqβle.trans haτ)).trans
      (by rw [hqBβ]; exact add_le_add hqβle le_rfl))
    hEa
  have EA := hEA j hjA i (not_not.1 hiA)
  have EB := hEB j hjB i (not_not.1 hiB)
  -- the move identifies the two array entries
  let π : (p.idx ⊕ q.idx) ⊕ β ≃ (pB.idx ⊕ qB.idx) ⊕ β :=
    Equiv.sumCongr (Equiv.sumCongr eP eQ) (Equiv.refl β)
  have Mv : W.DiagramEq (X := A) (Y := B)
      (fun t => seqJoint (a.family i) (Sum.elim (b.family j) Y0) (Equiv.sumAssoc _ _ _ t))
      (fun t => seqJoint (aB.family i) (Sum.elim (bB.family j) Y)
        (Equiv.sumAssoc _ _ _ (π t))) := by
    have h := infra_612s_comp hY0 (fun t : (p.idx ⊕ q.idx) ⊕ β => match t with
      | Sum.inl (Sum.inl k) => Sum.inl (Sum.inl (Sum.inl (i, k)))
      | Sum.inl (Sum.inr l) => Sum.inl (Sum.inl (Sum.inr (j, l)))
      | Sum.inr c => Sum.inr c) (by rintro ((k | l) | c) ((k' | l') | c') h <;> simp_all)
    refine infra_613s_diagramEq_of_eq h (by rintro ((k | l) | c) <;> rfl) ?_
    rintro ((k | l) | c)
    · exact congrArg (fun k' => (⟨(a.family i k').1, f.onVertex (a.family i k').1
        (a.family i k').2⟩ : Occurrence K S (W.asSystem hμ' B)))
        (eP.symm_apply_apply k).symm
    · exact congrArg (fun l' => (⟨(b.family j l').1, f.onVertex (b.family j l').1
        (b.family j l').2⟩ : Occurrence K S (W.asSystem hμ' B)))
        (eQ.symm_apply_apply l).symm
    · rfl
  have EB' := infra_79s_dEq_transport EB π
    (xs' := fun t => alignJoint (Equiv.sumCongr exB eyB).symm
      (typeJoint (p := xB.join yB) Y) (π t))
    (ys' := fun t => seqJoint (aB.family i) (Sum.elim (bB.family j) Y)
      (Equiv.sumAssoc _ _ _ (π t)))
    (fun _ => rfl) (fun _ => rfl)
  have DJB := infra_612s_dEq_of_sameGalois hJB' Y hpqBμ' (hβμ.trans_le hμμ')
  have DJB' := infra_79s_dEq_transport (W.diagram_symm _ _ _ _ DJB) π
    (xs' := fun t => alignJoint (Equiv.sumCongr exB eyB).symm
      (typeJoint (p := xB.join yB) Y) (π t))
    (ys' := alignJoint (e'.symm.trans (Equiv.sumCongr eP.symm eQ.symm)) (typeJoint (p := jB') Y))
    (fun _ => rfl) (by rintro ((k | l) | c) <;> rfl)
  exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ L1)
    (W.diagram_trans _ _ _ _ _ _ DJ
      (W.diagram_trans _ _ _ _ _ _ EA
        (W.diagram_trans _ _ _ _ _ _ Mv
          (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ EB') DJB'))))


/-- A set of size `≤ c` and an `ι`-indexed family of sets of size `≤ c` (with `c ≤ #ι`
infinite) do not cover a type of size `> #ι`. -/
theorem infra_612s_tiedFreeMixed_copy {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν μ' : Cardinal.{u}}
    {hν : ν ∈ W.eligible} {hμ' : μ' ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ' hμ'}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ' B))
    (q : TupleOver K S W hν A)
    (qB qB' : TupleOver K S W hμ' B)
    (eB : q.idx ≃ qB.idx) (r : qB'.idx ≃ qB.idx)
    (hR : SameGaloisType qB qB' (Equiv.refl qB.idx) r)
    (hνμ' : ν ≤ μ') (hq : #qB.idx < μ')
    (h : General.IsTiedFreeMixed f q qB eB) :
    General.IsTiedFreeMixed f q qB' (eB.trans r.symm) := by
  intro seq ι Z Z0 h1 h2 h3 hmove
  have D1 := h seq Z Z0 h1 h2 h3 hmove
  have D2 := infra_612s_dEq_of_sameGalois hR Z hq (h3.trans_le hνμ')
  have D3 := infra_612s_dEq_comp D2 (Sum.map eB id)
    (Sum.map_injective.mpr ⟨eB.injective, Function.injective_id⟩)
    (xs' := General.infra612Anchored eB qB.incl qB.val Z)
    (ys' := General.infra612Anchored (eB.trans r.symm) qB'.incl qB'.val Z)
    (by rintro (a | b) <;> rfl) (by rintro (a | b) <;> rfl)
  exact W.diagram_trans _ _ _ _ _ _ D1 D3

/-- **A level-`μ` copy of a tied product is a tied product (any scheme; port of
`infra_612_isProductTied_copy`).** Given a tied free lift of `q` to the host of `p` at the level
`μ` (Theorem 6.10) and independence (clause 2) for `p, q`. -/
theorem infra_612s_isProductTied_copy {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    (p q : TupleOver K S W hμ A)
    (hy : ∃ (y : TupleOver K S W p.hν p.host) (ey : q.idx ≃ y.idx),
      y.ν = μ ∧ General.IsTiedFreeMixed p.incl q y ey)
    (Hind : ∀ (j₁ j₂ : TupleOver K S W hμ A) (e₁ : p.idx ⊕ q.idx ≃ j₁.idx)
      (e₂ : p.idx ⊕ q.idx ≃ j₂.idx),
              General.IsProductTied p q j₁ e₁ → General.IsProductTied p q j₂ e₂ →
              ∀ (j'₁ j'₂ : TupleOver K S W hμ A) (r₁ : j'₁.idx ≃ j₁.idx) (r₂ : j'₂.idx ≃ j₂.idx),
                SameGaloisType j₁ j'₁ (Equiv.refl j₁.idx) r₁ →
                SameGaloisType j₂ j'₂ (Equiv.refl j₂.idx) r₂ → j'₁.ν = μ → j'₂.ν = μ →
                SameGaloisType j'₁ j'₂ (r₁.trans e₁.symm) (r₂.trans e₂.symm))
    (j : TupleOver K S W hμ A) (e : p.idx ⊕ q.idx ≃ j.idx)
    (h : General.IsProductTied p q j e)
    (j' : TupleOver K S W hμ A) (r : j'.idx ≃ j.idx)
    (hR : SameGaloisType j j' (Equiv.refl j.idx) r) (hj' : j'.ν = μ) :
    General.IsProductTied p q j' (e.trans r.symm) := by
  obtain ⟨y, ey, hyν, hT⟩ := hy
  have h0 : General.IsProductTied p q (p.join y) (Equiv.sumCongr (Equiv.refl p.idx) ey) := by
    refine ⟨p, Equiv.refl _, SameGaloisType.refl p, y, ey, hT, ?_⟩
    have h : (Equiv.sumCongr (Equiv.refl p.idx) ey).symm.trans
        (Equiv.sumCongr (Equiv.refl p.idx) ey) = Equiv.refl (p.idx ⊕ y.idx) :=
      Equiv.symm_trans_self _
    exact h ▸ SameGaloisType.refl (p.join y)
  have h01 := Hind j (p.join y) e (Equiv.sumCongr (Equiv.refl p.idx) ey) h h0 j' (p.join y) r
    (Equiv.refl _) hR (SameGaloisType.refl _) hj' hyν
  refine ⟨p, Equiv.refl _, SameGaloisType.refl p, y, ey, hT, ?_⟩
  · have h2 := infra_612s_sameGalois_trans_equiv h01 (Equiv.sumCongr (Equiv.refl p.idx) ey)
    have heq2 : ((Equiv.refl (p.join y).idx).trans
        (Equiv.sumCongr (Equiv.refl p.idx) ey).symm).trans
        (Equiv.sumCongr (Equiv.refl p.idx) ey) = Equiv.refl (p.idx ⊕ y.idx) := by
      ext t
      exact Equiv.apply_symm_apply (Equiv.sumCongr (Equiv.refl p.idx) ey) t
    have heq1 : (r.trans e.symm).trans (Equiv.sumCongr (Equiv.refl p.idx) ey) =
        (e.trans r.symm).symm.trans (Equiv.sumCongr (Equiv.refl p.idx) ey) := rfl
    erw [heq2, heq1] at h2
    exact h2

/-- **Proposition 6.12 (any scheme): base change `(p ⊗ q)^B = p_B ⊗ q^B`, across eligible levels.**
-/
theorem infra_612s_base_change {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
        (p q : TupleOver K S W hμ A), p.ν = μ → q.ν = μ → #p.idx < μ → #q.idx < μ →
        (∀ μ', μ' ∈ T → ∀ (hμ' : μ' ∈ W.eligible), μ ≤ μ' →
          ∀ (B : W.Object μ' hμ')
            (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ' B))
            (_hf : W.permitted (X := A) (Y := B) f)
            (joint : TupleOver K S W hμ A) (e : p.idx ⊕ q.idx ≃ joint.idx)
            (pB qB jB jB' : TupleOver K S W hμ' B)
            (eP : p.idx ≃ pB.idx) (eQ : q.idx ≃ qB.idx) (eJ : joint.idx ≃ jB.idx)
            (e' : pB.idx ⊕ qB.idx ≃ jB'.idx),
            General.IsProductTied p q joint e →
            General.IsTiedFreeMixed f p pB eP → General.IsTiedFreeMixed f q qB eQ →
            General.IsTiedFreeMixed f joint jB eJ →
            General.IsProductTied pB qB jB' e' →
            joint.ν = μ → pB.ν = μ' → qB.ν = μ' →
            ∀ (jC jC' : TupleOver K S W hμ' B)
              (rC : jC.idx ≃ jB.idx) (rC' : jC'.idx ≃ jB'.idx),
            SameGaloisType jB jC (Equiv.refl jB.idx) rC →
            SameGaloisType jB' jC' (Equiv.refl jB'.idx) rC' → jC.ν = μ' → jC'.ν = μ' →
            SameGaloisType jC jC' ((rC.trans eJ.symm).trans e.symm)
              ((rC'.trans e'.symm).trans (Equiv.sumCongr eP.symm eQ.symm))) := by
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T1, h1, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  obtain ⟨T2, h2, Hex⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨T3, h3, Hind⟩ := infra_612s_indep W hW T5 hT5
  refine ⟨((tail.T ∩ T1) ∩ T2) ∩ T3, ((tail.subclass.inter h1).inter h2).inter h3, ?_⟩
  rintro μ ⟨⟨⟨hμT, hμ1⟩, hμ2⟩, hμ3⟩ hμ A p q hp hq hpμ hqμ μ' ⟨⟨⟨hμ'T, hμ'1⟩, hμ'2⟩, hμ'3⟩ hμ'
    hμμ' B f hf joint e pB qB jB jB' eP eQ eJ e' hprod hP hQ hJ hprodB hjν hpB hqB
    jC jC' rC rC' hRC hRC' hjC hjC'
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hpqμ : #(p.idx ⊕ q.idx) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hμ0.le hpμ hqμ
  have hpBμ' : #pB.idx < μ' := (Cardinal.mk_congr eP).symm.trans_lt (hpμ.trans_le hμμ')
  have hqBμ' : #qB.idx < μ' := (Cardinal.mk_congr eQ).symm.trans_lt (hqμ.trans_le hμμ')
  have hjBμ' : #jB.idx < μ' :=
    (Cardinal.mk_congr (e.trans eJ)).symm.trans_lt (hpqμ.trans_le hμμ')
  have hJC := infra_612s_tiedFreeMixed_copy f joint jB jC eJ rC hRC hμμ' hjBμ' hJ
  have hpBT : pB.ν ∈ T2 := by rw [hpB]; exact hμ'2
  obtain ⟨y, ey, hyν, -, hTy⟩ :=
    Hex μ' pB.ν hμ'2 hpBT hμ' pB.hν hpB.ge pB.incl pB.incl_arrow qB hqB hqBμ'
  have hprodC := infra_612s_isProductTied_copy pB qB ⟨y, ey, hyν.trans hpB, hTy⟩
    (Hind μ' hμ'3 hμ' B pB qB hpB hqB hpBμ' hqBμ') jB' e' hprodB jC' rC' hRC' hjC'
  exact infra_612s_base_change_level_joints hW tail hμT
    (fun q hq hqμ lam hlam => Hseq μ hμ1 hμ q hq hqμ lam hlam) p q hp hq hpμ hqμ hμ' hμ'T hμμ'
    B f hf joint e pB qB jC jC' eP eQ (eJ.trans rC.symm) (e'.trans rC'.symm)
    hprod hP hQ hJC hprodC hjν hjC hjC'

end
end AEC
