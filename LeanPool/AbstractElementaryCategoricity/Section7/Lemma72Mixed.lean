/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.IsolationBound
public import LeanPool.AbstractElementaryCategoricity.Section7.MixedLevel
public import LeanPool.AbstractElementaryCategoricity.Section7.Theorem79

/-!
# Lemma 7.2, last sentence (mixed levels)

English Lemma 7.2 ends: "The second assertion also holds when `A` is at a smaller eligible level
than `B`, provided `(u, c)` and the required uniform bounds are below the level of `A`."
`infra_72_over_B_isolation` is the same-level clause 2; this file states the mixed-level clause:
`A` at level `ν ≤ μ`, `B` at level `μ`, the bounds (`recursionClosedLevels`, `σ⁺ ≤ ν`, `|q| < ν`)
at the level of `A`, and the tied-free marginal hypothesis in its mixed form `IsTiedFreeMixed`.
Needed for Lemma 8.2(5) preservation across levels. Proved (AVA-8).
-/

@[expose] public section

namespace AEC
section

universe u
open Cardinal FirstOrder Function
variable {K : AbstractElementaryClass.{u}}

open Classical in
/-- **Mixed-level `hExt` alignment (proved; port of `infra_73_ext_align`, step (b) of
`infra_72_mixed_level`).** `hExt` read on any parameter list of `A` bounded below the level `ν`
of `A`, aligned along `e`, with `B` at a level `μ ≥ ν`. -/
theorem infra_72_ext_align_mixed
    {P : SingleModelData K} {ν μ : Cardinal.{u}} {hν : ν ∈ P.eligible} {hμ : μ ∈ P.eligible}
    (hνμ : ν ≤ μ)
    {A : P.scheme.Object ν hν} {B : P.scheme.Object μ hμ}
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hν A) (P.scheme.asSystem hμ B))
    (hf : P.scheme.permitted (X := A) (Y := B) f)
    (q : TupleOver K oneVertexShape P.scheme hν A)
    (qB : TupleOver K oneVertexShape P.scheme hμ B)
    (eB : q.idx ≃ qB.idx)
    {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
    (hqν : q.ν = ν) (hBν : qB.ν = μ) (hidxν : #q.idx < ν)
    (hExt : SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx))
    {γ : Type u} (Y : γ → Occurrence K oneVertexShape (P.scheme.asSystem hν A))
    (hγ : #γ < ν) :
    P.scheme.DiagramEq (X := q.host) (Y := qB.host)
      (alignJoint e (typeJoint (p := q) Y))
      (alignJoint (eB.symm.trans e) (typeJoint (p := qB.restrict f hf) Y)) := by
  have hqBidx : #qB.idx < ν := by
    rw [← Cardinal.mk_congr eB]; exact hidxν
  have hsum : #(qB.idx ⊕ γ) < ν := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (P.aleph0_le hν) hqBidx hγ
  have h0 := infra_78_diagramEq_of_sameGalois (P := P) hExt Y (by rw [hqν]; exact hsum)
    (by change #(qB.idx ⊕ γ) < qB.ν; rw [hBν]; exact hsum.trans_le hνμ)
  let eq : qB.idx ⊕ γ ≃ (uIdx ⊕ cIdx) ⊕ γ := Equiv.sumCongr (eB.symm.trans e) (Equiv.refl γ)
  have h1 := (P.scheme.diagram_reindex q.host qB.host eq _ _).mp h0
  have hL : (fun b => alignJoint eB (typeJoint (p := q) Y) (eq.symm b)) =
      alignJoint e (typeJoint (p := q) Y) := by
    funext b
    cases b with
    | inl k =>
      simp only [eq, alignJoint, typeJoint, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
        Sum.map_inl, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
    | inr w => rfl
  have hR : (fun b => alignJoint (Equiv.refl qB.idx)
        (typeJoint (p := qB.restrict f hf) Y) (eq.symm b)) =
      alignJoint (eB.symm.trans e) (typeJoint (p := qB.restrict f hf) Y) := by
    funext b
    cases b <;> rfl
  exact infra_73_diagramEq_of_eq h1 (congrFun hL) (congrFun hR)

open Classical in
/-- **Mixed-level tied move (proved; port of `infra_73_tied_move`).** For `f : A → B` with `A`
at level `ν` (base tuple hosted at `ν`, recursion closure at `ν`, `σ⁺ ≤ ν`) and `B` at `μ ≥ ν`,
every query from `B` of size at most `g(σ) + LS(K)` is a mixed sequence-move of a query from `A`,
for a long approximation sequence of `p`. -/
theorem infra_72_tied_move_mixed_rec
    (P : SingleModelData K) (σ : Cardinal.{u}) (hσ : ℵ₀ ≤ σ)
    {ν μ : Cardinal.{u}} (hν : ν ∈ P.eligible) (hrec : ν ∈ recursionClosedLevels P σ)
    (hσSucc : Order.succ σ ≤ ν)
    {hμ : μ ∈ P.eligible} (hνμ : ν ≤ μ)
    {A : P.scheme.Object ν hν} {B : P.scheme.Object μ hμ}
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hν A) (P.scheme.asSystem hμ B))
    (hf : P.scheme.permitted (X := A) (Y := B) f)
    (p : TupleOver K oneVertexShape P.scheme hν A) (hpν : p.ν = ν) (hidx : #p.idx ≤ σ)
    {β : Type u} (Y : β → Occurrence K oneVertexShape (P.scheme.asSystem hμ B))
    (hβ : #β ≤ P.g σ + ls K) :
    ∃ (seq : ApproximationSequence p)
      (Y0 : β → Occurrence K oneVertexShape (P.scheme.asSystem hν A)),
      seq.τ + ℵ₀ < #(seq.κIndex) ∧ #β ≤ seq.τ ∧ #β < ν ∧
        infra78IsMoveMixed f seq Y Y0 := by
  classical
  have hσlt : σ < ν := (Order.lt_succ σ).trans_le hσSucc
  obtain ⟨seq, -, -, hτ, hlong⟩ := infra_73_sequence_rec P σ hσ hν hrec hσSucc p hpν hidx
  have hβν : #β < ν := by
    have hg : P.g σ < ν :=
      (hν.1.closed P.g (Set.mem_insert_of_mem _ rfl)).below σ hσ hσlt
    exact hβ.trans_lt (add_lt_of_lt (P.aleph0_le hν) hg (P.ls_lt hν))
  let xs : seq.κIndex × p.idx → Occurrence K oneVertexShape (P.scheme.asSystem hν A) :=
    fun ij => seq.family ij.1 ij.2
  have hα : #(seq.κIndex × p.idx) < ν := seq.concat_bounded
  obtain ⟨Y0, hY0⟩ := infra_78_move_mixed f hf hνμ xs Y hα hβν
  refine ⟨seq, Y0, hlong, hβ.trans hτ, hβν, ?_⟩
  intro i
  have h := infra_73_scheme_comp hY0
    (fun t : p.idx ⊕ β => Sum.map (fun j => (i, j)) id t)
  exact infra_73_diagramEq_of_eq h (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)

open Classical in
/-- **Mixed tied freeness transfers along equal Galois types over `B` (proved; step (d) of
`infra_72_mixed_level`).** If `qB` is a mixed tied-free extension of `q` and `q''` has the same
Galois type as `qB` over `B` (identity on indices), then `q''` is a mixed tied-free extension of
`q` as well. -/
theorem infra_72_tiedFreeMixed_of_sameGalois
    {P : SingleModelData K} {ν μ : Cardinal.{u}} {hν : ν ∈ P.eligible} {hμ : μ ∈ P.eligible}
    (hνμ : ν ≤ μ)
    {A : P.scheme.Object ν hν} {B : P.scheme.Object μ hμ}
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hν A) (P.scheme.asSystem hμ B))
    (q : TupleOver K oneVertexShape P.scheme hν A)
    (qB q'' : TupleOver K oneVertexShape P.scheme hμ B)
    {ι0 : Type u} (eB : q.idx ≃ ι0) (eq'' : q''.idx ≃ ι0) (eqB : qB.idx ≃ ι0)
    (hBν : μ ≤ qB.ν) (hν'' : μ ≤ q''.ν) (hidx : #ι0 < ν)
    (hT : IsTiedFreeMixed f q qB (eB.trans eqB.symm))
    (hSame : SameGaloisType qB q'' eqB eq'') :
    IsTiedFreeMixed f q q'' (eB.trans eq''.symm) := by
  intro seq ι Z Z0 hlong hιτ hιν hmove
  have d1 := hT seq Z Z0 hlong hιτ hιν hmove
  have hs : #(ι0 ⊕ ι) < ν := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (P.aleph0_le hν) hidx hιν
  have d2 := infra_78_diagramEq_of_sameGalois hSame Z
    (hs.trans_le (hνμ.trans hBν)) (hs.trans_le (hνμ.trans hν''))
  have d1' := infra_73_diagramEq_of_eq d1 (fun _ => rfl)
    (ys' := fun t => alignJoint eqB (typeJoint (p := qB) Z) (Sum.map (eB) id t))
    (fun t => by
      cases t with
      | inl k =>
        simp only [infra612Anchored, alignJoint, typeJoint, Sum.map_inl, Equiv.trans_apply]
      | inr j => rfl)
  have d2' := infra_73_scheme_comp d2 (Sum.map eB id)
  have d := P.scheme.diagram_trans q.host qB.host q''.host _ _ _ d1' d2'
  exact infra_73_diagramEq_of_eq d (fun _ => rfl) (fun t => by
    cases t with
    | inl k =>
      simp only [infra612Anchored, alignJoint, typeJoint, Sum.map_inl, Equiv.trans_apply]
    | inr j => rfl)

open Classical in
/-- **Same `u`-marginal over `A` (proved; step (a) of `infra_72_mixed_level`).** If the
`u`-marginal of `qB` is a mixed tied-free extension of that of `q` and a competitor `q''` over `B`
has the same `u`-marginal type over `B`, then `q''` read over `A` has the same `u`-marginal type
as `q` over `A`. Only the bounds at the level `ν` of `A` are used: the competitor's marginal is
first realized at level `ν` (`infra_78_same_level_realization`), the bounded tests are compared
there (`infra_78_sameGalois_of_diagramEq`), and the result is carried back. -/
theorem infra_72_marginal_over_A_mixed
    (P : SingleModelData K) (σ : Cardinal.{u}) (hσ : ℵ₀ ≤ σ)
    {ν μ : Cardinal.{u}} (hν : ν ∈ P.eligible) (hμ : μ ∈ P.eligible) (hνμ : ν ≤ μ)
    (hrec : ν ∈ recursionClosedLevels P σ) (hσSucc : Order.succ σ ≤ ν)
    {A : P.scheme.Object ν hν} {B : P.scheme.Object μ hμ}
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hν A) (P.scheme.asSystem hμ B))
    (hf : P.scheme.permitted (X := A) (Y := B) f)
    (q : TupleOver K oneVertexShape P.scheme hν A)
    (qB q'' : TupleOver K oneVertexShape P.scheme hμ B)
    (eB : q.idx ≃ qB.idx)
    {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx) (e'' : q''.idx ≃ uIdx ⊕ cIdx)
    (hqν : q.ν = ν) (hBν : μ ≤ qB.ν) (hν'' : μ ≤ q''.ν)
    (hidx : #q.idx ≤ σ)
    (hMargTied : IsTiedFreeMixed f (q.marginal e) (qB.marginal (eB.symm.trans e))
      (Equiv.refl uIdx))
    (hMargB : SameGaloisType (qB.marginal (eB.symm.trans e)) (q''.marginal e'')
      (Equiv.refl uIdx) (Equiv.refl uIdx)) :
    SameGaloisType (q.marginal e) ((q''.restrict f hf).marginal e'')
      (Equiv.refl uIdx) (Equiv.refl uIdx) := by
  classical
  have hσlt : σ < ν := (Order.lt_succ σ).trans_le hσSucc
  have huidx : #uIdx ≤ #q.idx :=
    Cardinal.mk_le_of_injective (f := fun i : uIdx => e.symm (Sum.inl i))
      (fun a b h => Sum.inl.inj (e.symm.injective h))
  have huσ : #uIdx ≤ σ := huidx.trans hidx
  have huν : #uIdx < ν := huσ.trans_lt hσlt
  let r : TupleOver K oneVertexShape P.scheme hν A := (q''.restrict f hf).marginal e''
  obtain ⟨r', e', hr'ν, hR⟩ := infra_78_same_level_realization r huν
  obtain ⟨seqU, -, -, hτU, hlongU⟩ :=
    infra_73_sequence_rec P σ hσ hν hrec hσSucc (q.marginal e) hqν huσ
  have hg : P.g σ < ν :=
    (hν.1.closed P.g (Set.mem_insert_of_mem _ rfl)).below σ hσ hσlt
  have hD : ∀ {β : Type u} (Y : β → Occurrence K oneVertexShape (P.scheme.asSystem hν A)),
      #β ≤ P.g σ + ls K →
      P.scheme.DiagramEq (X := (q.marginal e).host) (Y := r'.host)
        (alignJoint e'.symm (typeJoint (p := q.marginal e) Y)) (typeJoint (p := r') Y) := by
    intro β Y hβ
    have hβν : #β < ν := hβ.trans_lt (add_lt_of_lt (P.aleph0_le hν) hg (P.ls_lt hν))
    have hcard : #(uIdx ⊕ β) < ν := by
      rw [mk_sum, lift_id, lift_id]
      exact add_lt_of_lt (P.aleph0_le hν) huν hβν
    have hmv : infra78IsMoveMixed f seqU (pushParams f Y) Y := by
      intro i
      have h := P.scheme.diagram_preserved A B f hf (seqJoint (seqU.family i) Y) hcard
        (hcard.trans_le hνμ)
      exact infra_73_diagramEq_of_eq h (fun _ => rfl) (fun t => by cases t <;> rfl)
    have d1 := hMargTied seqU (pushParams f Y) Y hlongU (hβ.trans hτU) hβν hmv
    have d2 := infra_78_diagramEq_of_sameGalois (P := P) hMargB (pushParams f Y)
      ((hcard.trans_le hνμ).trans_le hBν) ((hcard.trans_le hνμ).trans_le hν'')
    have d1' := infra_73_diagramEq_of_eq d1 (fun t => (by cases t <;> rfl :
        typeJoint (p := q.marginal e) Y t = alignJoint (Equiv.refl uIdx)
          (typeJoint (p := q.marginal e) Y) t))
      (fun t => (by cases t <;> rfl :
        infra612Anchored (Equiv.refl uIdx) (qB.marginal (eB.symm.trans e)).incl
          (qB.marginal (eB.symm.trans e)).val (pushParams f Y) t =
        alignJoint (Equiv.refl uIdx) (typeJoint (p := qB.marginal (eB.symm.trans e))
          (pushParams f Y)) t))
    have d := P.scheme.diagram_trans _ _ _ _ _ _ d1' d2
    have d' := infra_73_diagramEq_of_eq d (fun _ => rfl)
      (ys' := typeJoint (p := r) Y) (fun t => by cases t <;> rfl)
    have d3 := infra_78_diagramEq_of_sameGalois hR Y
      (hcard.trans_le ((hνμ.trans hν'')))
      (by rw [hr'ν]; exact hcard)
    have d3' := infra_73_diagramEq_of_eq d3 (xs' := typeJoint (p := r) Y)
      (fun t => by cases t <;> rfl) (fun _ => rfl)
    have D := P.scheme.diagram_trans _ _ _ _ _ _ d' d3'
    have D1 := infra_73_scheme_comp D (Sum.map e' id)
    exact infra_73_diagramEq_of_eq D1 (fun t => by cases t <;> rfl)
      (fun t => by cases t <;> simp [alignJoint, typeJoint])
  have hS := infra_78_sameGalois_of_diagramEq P σ hσ hν hrec hσlt (q.marginal e) r' e'.symm
    huσ hqν hr'ν hD
  have h12 := infra_73_sgt_uncommon hR
  have hfin := infra_612_galois_trans_last_base h12 (SameGaloisType.symm hS) σ hσ hσlt
    huσ hqν
  have hE : ((Equiv.refl r.idx).trans e'.symm).trans e'.symm.symm = Equiv.refl r.idx := by
    ext k
    simp only [Equiv.trans_apply, Equiv.refl_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  have hfin' : SameGaloisType r (q.marginal e) (Equiv.refl r.idx)
      (Equiv.refl (q.marginal e).idx) := by
    exact cast (congrArg (fun E => SameGaloisType r (q.marginal e) E
      (Equiv.refl (q.marginal e).idx)) hE) hfin
  exact SameGaloisType.symm hfin'

open Classical in
/-- **A level-`ν` hull between `A` and `B` containing a small list (proved; toward the mixed
`infra_73_tied_answer`).** For `f : A → B` with `A` at level `ν` and a list `Z` of `B` of size
`< ν`, there is an object `B₀` at level `ν` with `A → B₀ → B` factoring `f` and `Z` coming from
`B₀` (strong hull of size exactly `ν`, as in `infra_78_same_level_realization`). This replaces the
structural isomorphism `A ≅ B` of the same-level proof: the same-level `infra_73_tied_answer` can
be run at level `ν` over `A → B₀`. -/
theorem infra_72_level_hull {P : SingleModelData K} {ν μ : Cardinal.{u}}
    {hν : ν ∈ P.eligible} {hμ : μ ∈ P.eligible}
    {A : P.scheme.Object ν hν} {B : P.scheme.Object μ hμ}
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hν A) (P.scheme.asSystem hμ B))
    {ι : Type u} (Z : ι → Occurrence K oneVertexShape (P.scheme.asSystem hμ B))
    (hι : #ι < ν) :
    ∃ (B₀ : P.scheme.Object ν hν)
      (f₀ : SystemArrow K oneVertexShape (P.scheme.asSystem hν A) (P.scheme.asSystem hν B₀))
      (j : SystemArrow K oneVertexShape (P.scheme.asSystem hν B₀) (P.scheme.asSystem hμ B))
      (Z₀ : ι → Occurrence K oneVertexShape (P.scheme.asSystem hν B₀)),
      (∀ a, j.onVertex PUnit.unit (f₀.onVertex PUnit.unit a) = f.onVertex PUnit.unit a) ∧
      ∀ k, Z k = ⟨(Z₀ k).1, j.onVertex (Z₀ k).1 (Z₀ k).2⟩ := by
  classical
  have hνinf : ℵ₀ ≤ ν := P.aleph0_le hν
  let N : Model K.τ := B.model
  have hN : K.Mem N := B.mem
  let i : Language.Embedding K.τ A.model.carrier N.carrier := f.onVertex PUnit.unit
  have hi : K.Strong i := f.onVertex_strong PUnit.unit
  let x : ι → N.carrier := fun k => B.val (Z k)
  have hνN : ν ≤ Model.card N := by
    have h1 : #A.model.carrier ≤ #N.carrier := Cardinal.mk_le_of_injective i.injective
    have h2 : #A.model.carrier = ν := A.card
    change ν ≤ #N.carrier
    rw [← h2]; exact h1
  have hS : #↥(Set.range i ∪ Set.range x) ≤ ν := by
    refine (mk_union_le _ _).trans ?_
    have h := add_le_add ((mk_range_le (f := i)).trans (le_of_eq A.card))
      ((mk_range_le (f := x)).trans hι.le)
    rwa [add_eq_self hνinf] at h
  obtain ⟨M, j, hM, hj, hcM, hcov⟩ :=
    exists_strong_hull_exact_card K ν (P.ls_lt hν).le hνinf N hN hνN _ hS
  have himgA : ∀ a, ∃ t, j t = i a := fun a => hcov _ (Or.inl ⟨a, rfl⟩)
  have himgX : ∀ k, ∃ t, j t = x k := fun k => hcov _ (Or.inr ⟨k, rfl⟩)
  let i' : Language.Embedding K.τ A.model.carrier M.carrier := factorEmbedding i j himgA
  have hi' : K.Strong i' := strong_factorEmbedding i j hi hj himgA
  choose y hy using himgX
  let B₀ : SMObject K ν := SMObject.ofModel M hM hcM
  let eB : M.carrier ≃[K.τ] B₀.model.carrier := SMObject.ofModelEquiv M hM hcM
  have heB : K.Strong eB.toEmbedding := strong_of_equiv K eB hM
  have heBs : K.Strong eB.symm.toEmbedding := strong_of_equiv K eB.symm B₀.mem
  let inclB : Language.Embedding K.τ A.model.carrier B₀.model.carrier := eB.toEmbedding.comp i'
  have hinclB : K.Strong inclB := K.strong_trans i' eB.toEmbedding hi' heB
  let back : Language.Embedding K.τ B₀.model.carrier N.carrier := j.comp eB.symm.toEmbedding
  have hback : K.Strong back := K.strong_trans eB.symm.toEmbedding j heBs hj
  refine ⟨B₀, oneVertexArrow inclB hinclB, oneVertexArrow back hback,
    fun k => B₀.occ (eB (y k)), ?_, ?_⟩
  · intro a
    change j (eB.symm (eB (i' a))) = i a
    rw [eB.symm_apply_apply]
    exact factorEmbedding_apply i j himgA a
  · intro k
    change Z k = B.occ (j (eB.symm (eB (y k))))
    rw [eB.symm_apply_apply, hy k]
    rfl

open Classical in
/-- **Mixed tied freeness restricts to a level-`ν` factor (proved; toward the mixed
`infra_73_tied_answer`).** If `f : A → B` factors as `A → B₀ → B` with `B₀` at the level `ν` of
`A`, a mixed tied-free extension `qB` over `B` read back over `B₀` is a same-level tied-free
extension along `f₀ : A → B₀`. -/
theorem infra_72_tiedFree_restrict_factor {P : SingleModelData K} {ν μ : Cardinal.{u}}
    {hν : ν ∈ P.eligible} {hμ : μ ∈ P.eligible} (hνμ : ν ≤ μ)
    {A B₀ : P.scheme.Object ν hν} {B : P.scheme.Object μ hμ}
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hν A) (P.scheme.asSystem hμ B))
    (f₀ : SystemArrow K oneVertexShape (P.scheme.asSystem hν A) (P.scheme.asSystem hν B₀))
    (j : SystemArrow K oneVertexShape (P.scheme.asSystem hν B₀) (P.scheme.asSystem hμ B))
    (hj : P.scheme.permitted (X := B₀) (Y := B) j)
    (hcomp : ∀ a, j.onVertex PUnit.unit (f₀.onVertex PUnit.unit a) = f.onVertex PUnit.unit a)
    (q : TupleOver K oneVertexShape P.scheme hν A)
    (qB : TupleOver K oneVertexShape P.scheme hμ B) (eB : q.idx ≃ qB.idx)
    (hidx : #q.idx < ν)
    (hT : IsTiedFreeMixed f q qB eB) :
    IsTiedFree f₀ q (qB.restrict j hj) eB := by
  intro seq ι Z Z0 hlong hι hιν hmv
  have hmv' : infra78IsMoveMixed f seq (pushParams j Z) Z0 := by
    intro i
    have hcard : #(q.idx ⊕ ι) < ν := by
      rw [mk_sum, lift_id, lift_id]
      exact add_lt_of_lt (P.aleph0_le hν) hidx hιν
    have h0 := hmv i
    have h1 := P.scheme.diagram_preserved B₀ B j hj
      (seqJoint (fun k => ⟨(seq.family i k).1, f₀.onVertex (seq.family i k).1
        (seq.family i k).2⟩) Z) hcard (hcard.trans_le hνμ)
    have h2 := P.scheme.diagram_trans _ _ _ _ _ _ h0 h1
    refine infra_73_diagramEq_of_eq h2 (fun _ => rfl) (fun t => ?_)
    rcases t with k | k
    · exact Sigma.ext rfl (heq_of_eq (hcomp (seq.family i k).2))
    · rfl
  have T := hT seq (pushParams j Z) Z0 hlong hι hιν hmv'
  exact infra_73_diagramEq_of_eq T (fun _ => rfl) (fun t => by cases t <;> rfl)

open Classical in
/-- Galois-type equality passes to marginals taken along a common index split. -/
theorem infra_72_sgt_marginal {P : SingleModelData K} {ν : Cardinal.{u}} {hν : ν ∈ P.eligible}
    {A : P.scheme.Object ν hν} {t1 t2 : TupleOver K oneVertexShape P.scheme hν A} {ι : Type u}
    {e1 : t1.idx ≃ ι} {e2 : t2.idx ≃ ι} (h : SameGaloisType t1 t2 e1 e2)
    {uIdx cIdx : Type u} (E : ι ≃ uIdx ⊕ cIdx) :
    SameGaloisType (t1.marginal (e1.trans E)) (t2.marginal (e2.trans E))
      (Equiv.refl uIdx) (Equiv.refl uIdx) := by
  rcases h with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
  exact ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun i => hv (E.symm (Sum.inl i))⟩

open Classical in
/-- Restricting both sides of a Galois-type equality along one permitted arrow. -/
theorem infra_72_sgt_restrict {P : SingleModelData K} {ν μ : Cardinal.{u}}
    {hν : ν ∈ P.eligible} {hμ : μ ∈ P.eligible}
    {A : P.scheme.Object ν hν} {B : P.scheme.Object μ hμ}
    (g : SystemArrow K oneVertexShape (P.scheme.asSystem hν A) (P.scheme.asSystem hμ B))
    (hg : P.scheme.permitted (X := A) (Y := B) g)
    {t1 t2 : TupleOver K oneVertexShape P.scheme hμ B} {ι : Type u}
    {e1 : t1.idx ≃ ι} {e2 : t2.idx ≃ ι} (h : SameGaloisType t1 t2 e1 e2) :
    SameGaloisType (t1.restrict g hg) (t2.restrict g hg) e1 e2 := by
  rcases h with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, fun v => ?_, hv⟩
  change (f1.onVertex v).comp ((t1.incl.onVertex v).comp (g.onVertex v)) =
    (f2.onVertex v).comp ((t2.incl.onVertex v).comp (g.onVertex v))
  have h := congrArg (fun k => FirstOrder.Language.Embedding.comp k (g.onVertex v)) (hc v)
  simp only [FirstOrder.Language.Embedding.comp_assoc] at h ⊢
  exact h

open Classical in
/-- `hExt` along `f` read along a factorization `A → B₀ → B`. -/
theorem infra_72_ext_factor {P : SingleModelData K} {ν μ : Cardinal.{u}}
    {hν : ν ∈ P.eligible} {hμ : μ ∈ P.eligible}
    {A B₀ : P.scheme.Object ν hν} {B : P.scheme.Object μ hμ}
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hν A) (P.scheme.asSystem hμ B))
    (hf : P.scheme.permitted (X := A) (Y := B) f)
    (f₀ : SystemArrow K oneVertexShape (P.scheme.asSystem hν A) (P.scheme.asSystem hν B₀))
    (hf₀ : P.scheme.permitted (X := A) (Y := B₀) f₀)
    (j : SystemArrow K oneVertexShape (P.scheme.asSystem hν B₀) (P.scheme.asSystem hμ B))
    (hj : P.scheme.permitted (X := B₀) (Y := B) j)
    (hcomp : ∀ a, j.onVertex PUnit.unit (f₀.onVertex PUnit.unit a) = f.onVertex PUnit.unit a)
    (q : TupleOver K oneVertexShape P.scheme hν A)
    (qB : TupleOver K oneVertexShape P.scheme hμ B) (eB : q.idx ≃ qB.idx)
    (hExt : SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx)) :
    SameGaloisType q ((qB.restrict j hj).restrict f₀ hf₀) eB (Equiv.refl qB.idx) := by
  rcases hExt with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, fun v => ?_, hv⟩
  cases v
  ext a
  have h := DFunLike.congr_fun (hc PUnit.unit) a
  change f1.onVertex _ (q.incl.onVertex _ a) =
    f2.onVertex _ (qB.incl.onVertex _ (j.onVertex _ (f₀.onVertex _ a)))
  rw [hcomp]
  exact h

open Classical in
/-- **Mixed Lemma 7.2 tied step (proved; mixed `infra_73_tied_of_isolated`), bounds at the level
`ν` of `A` only.** If `q` over `A` is relatively isolated over `u`, `qB` over `B` extends `q`, and
the `u`-marginal of `qB` is a mixed tied-free extension, then `qB` is a mixed tied-free extension
of `q`. Per query `Z` of `B`: a level-`ν` hull `A → B₀ → B` containing `Z`
(`infra_72_level_hull`), `qB` read over `B₀` and realized at level `ν`, the same-level
`infra_73_tied_of_isolated` at `ν`, and the answer carried back along `B₀ → B`. -/
theorem infra_72_tied_of_isolated_mixed
    (P : SingleModelData K) (σ : Cardinal.{u}) (hσ : ℵ₀ ≤ σ)
    {ν μ : Cardinal.{u}} (hν : ν ∈ P.eligible) (hμ : μ ∈ P.eligible) (hνμ : ν ≤ μ)
    (hrec : ν ∈ recursionClosedLevels P σ) (hσSucc : Order.succ σ ≤ ν)
    {A : P.scheme.Object ν hν} {B : P.scheme.Object μ hμ}
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hν A) (P.scheme.asSystem hμ B))
    (hf : P.scheme.permitted (X := A) (Y := B) f)
    (q : TupleOver K oneVertexShape P.scheme hν A)
    (qB : TupleOver K oneVertexShape P.scheme hμ B)
    (eB : q.idx ≃ qB.idx)
    {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
    (hqν : q.ν = ν) (hBν : μ ≤ qB.ν)
    (hidx : #q.idx ≤ σ) (hidxν : #q.idx < ν)
    (hIso : IsRelativelyIsolated q e)
    (hExt : SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx))
    (hMargTied : IsTiedFreeMixed f (q.marginal e) (qB.marginal (eB.symm.trans e))
      (Equiv.refl uIdx)) :
    IsTiedFreeMixed f q qB eB := by
  classical
  intro seq ι Z Z0 hlong hι hιν hmv
  have hσlt : σ < ν := (Order.lt_succ σ).trans_le hσSucc
  obtain ⟨B₀, f₀, j, Z₁, hcomp, hZ⟩ := infra_72_level_hull f Z hιν
  have hqBidx : #qB.idx < ν := by rw [← Cardinal.mk_congr eB]; exact hidxν
  obtain ⟨r', e', hr'ν, hR⟩ := infra_78_same_level_realization (qB.restrict j trivial) hqBidx
  have hExt0 := infra_72_ext_factor f hf f₀ trivial j trivial hcomp q qB eB hExt
  have hRr := infra_72_sgt_restrict f₀ trivial hR
  have hExt' := infra_612_galois_trans_last_base hExt0 hRr σ hσ hσlt hidx hr'ν
  have huidx : #uIdx ≤ #q.idx :=
    Cardinal.mk_le_of_injective (f := fun i : uIdx => e.symm (Sum.inl i))
      (fun a b h => Sum.inl.inj (e.symm.injective h))
  have huν : #uIdx < ν := huidx.trans_lt hidxν
  have hM1 := infra_72_tiedFree_restrict_factor hνμ f f₀ j trivial hcomp (q.marginal e)
    (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx) huν hMargTied
  have hSame := infra_72_sgt_marginal hR (eB.symm.trans e)
  have hMT : IsTiedFree f₀ (q.marginal e) (r'.marginal ((eB.trans e'.symm).symm.trans e))
      (Equiv.refl uIdx) :=
    infra_72_tiedFreeMixed_of_sameGalois le_rfl f₀ (q.marginal e)
      ((qB.restrict j trivial).marginal ((Equiv.refl _).trans (eB.symm.trans e)))
      (r'.marginal ((eB.trans e'.symm).symm.trans e))
      (Equiv.refl uIdx) (Equiv.refl uIdx) (Equiv.refl uIdx)
      ((hνμ.trans hBν)) hr'ν.ge huν hM1 hSame
  have hT0 := infra_73_tied_of_isolated P σ hσ hν hrec hσSucc f₀ trivial q r'
    (eB.trans e'.symm) e hqν hr'ν hidx hidxν hIso hExt' hMT
  have hcard : #(q.idx ⊕ ι) < ν := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (P.aleph0_le hν) hidxν hιν
  have hmv0 : infra73IsMove f₀ seq Z₁ Z0 := by
    intro i
    have hp := P.scheme.diagram_preserved B₀ B j trivial
      (seqJoint (fun k => ⟨(seq.family i k).1, f₀.onVertex (seq.family i k).1
        (seq.family i k).2⟩) Z₁) hcard (hcard.trans_le hνμ)
    have hp' := infra_73_diagramEq_of_eq hp (fun _ => rfl)
      (ys' := seqJoint (fun k => ⟨(seq.family i k).1, f.onVertex (seq.family i k).1
        (seq.family i k).2⟩) Z) (fun t => by
          rcases t with k | k
          · exact Sigma.ext rfl (heq_of_eq (hcomp (seq.family i k).2))
          · exact (hZ k).symm)
    exact P.scheme.diagram_trans _ _ _ _ _ _ (hmv i) (P.scheme.diagram_symm _ _ _ _ hp')
  have ans := hT0 seq Z₁ Z0 hlong hι hιν hmv0
  have hb : #(qB.idx ⊕ ι) < ν := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (P.aleph0_le hν) hqBidx hιν
  have d := infra_78_diagramEq_of_sameGalois hR Z₁
    (hb.trans_le (hνμ.trans hBν)) (by rw [hr'ν]; exact hb)
  have d1 := infra_73_scheme_comp d (Sum.map eB id)
  have d2 := infra_73_diagramEq_of_eq d1
    (xs' := infra612Anchored eB qB.incl qB.val Z)
    (ys' := infra612Anchored (eB.trans e'.symm) r'.incl r'.val Z₁)
    (fun t => by
      rcases t with k | k
      · rfl
      · change _ = (⟨(Z k).1, qB.incl.onVertex (Z k).1 (Z k).2⟩ :
          Occurrence K oneVertexShape (P.scheme.asSystem qB.hν qB.host))
        rw [hZ k]
        rfl)
    (fun t => by cases t <;> rfl)
  exact P.scheme.diagram_trans _ _ _ _ _ _ ans (P.scheme.diagram_symm _ _ _ _ d2)

open Classical in
/-- **Testing over `B` at an eligible level (proved; step 1 of `infra_72_mixed_level`).** The
differing test of `infra_73_differing_test` at any eligible level `μ` with `σ⁺ ≤ μ`: two bounded
tuples over `A` with different Galois types already differ on a parameter query of size at most
`g(σ) + LS(K)`. English Theorem 6.6 holds at every eligible level (`ClosedLevel.of_closurePoint`);
the recursion-closure hypothesis of `infra_73_differing_test` is not used by its proof. This is
the "testing theorem identifies the types over B" step of the English proof, run at the level of
`B` with the test bound `g(σ)` below the level of `A`. -/
theorem infra_72_mixed_differing_test
    (P : SingleModelData K) (σ : Cardinal.{u}) (hσ : ℵ₀ ≤ σ)
    {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible) (hσSucc : Order.succ σ ≤ μ)
    {A : P.scheme.Object μ hμ}
    (q q' : TupleOver K oneVertexShape P.scheme hμ A) {ι : Type u}
    (e : q.idx ≃ ι) (e' : q'.idx ≃ ι)
    (hqν : q.ν = μ) (hq'ν : q'.ν = μ)
    (hidx : #q.idx ≤ σ) (_hidxμ : #q.idx < μ)
    (hneq : ¬ SameGaloisType q q' e e') :
    ∃ (β : Type u) (Z : β → Occurrence K oneVertexShape (P.scheme.asSystem hμ A)),
      #β ≤ P.g σ + ls K ∧
      ¬ P.scheme.DiagramEq (X := q.host) (Y := q'.host)
        (alignJoint e (typeJoint (p := q) Z))
        (alignJoint e' (typeJoint (p := q') Z)) := by
  classical
  by_contra hall
  push Not at hall
  have hσlt : σ < μ := (Order.lt_succ σ).trans_le hσSucc
  have hL : ClosedLevel K P.E P.D P.g μ := by
    have : CategoricalUnbounded K := P.D.categoricalUnbounded
    exact ClosedLevel.of_closurePoint P.tester hμ.1 hμ.2
  let fA := SystemArrow.refl (P.scheme.asSystem hμ A)
  have hExt : SameGaloisType q (q'.restrict fA trivial) (e.trans e'.symm) (Equiv.refl q'.idx) := by
    refine infra_610_same_galois fA trivial q q' (e.trans e'.symm) σ hσ hσlt hidx hqν hq'ν hL ?_
    intro β hβ ρ hρinf hρμ params hjoint h0 h1
    let Z : β → Occurrence K oneVertexShape (P.scheme.asSystem hμ A) :=
      fun b => A.occ (params b)
    have hDE := hall β Z hβ
    have hcong : #(ι ⊕ β) = #(q'.idx ⊕ β) :=
      (Cardinal.mk_congr (Equiv.sumCongr e' (Equiv.refl β))).symm
    have hαμ : #(ι ⊕ β) < μ := by
      rw [hcong]
      exact hjoint.trans_lt hρμ
    have hαle : #(ι ⊕ β) ≤ ρ := by
      rw [hcong]; exact hjoint
    convert infra_612_test_of_diagram
      (alignJoint e (typeJoint (p := q) Z))
      (alignJoint e' (typeJoint (p := q') Z)) hDE
      (by simpa [hqν] using hαμ) (by simpa [hq'ν] using hαμ)
      μ hμ (by simpa [hqν] using q.host.card) (by simpa [hq'ν] using q'.host.card)
      hρinf hρμ hjoint (Sum.map e' (fun b : β => b)) hαle h0 h1 using 2
    · next c =>
        cases c with
        | inl i =>
          simp only [Sum.map_inl, alignJoint, typeJoint, Equiv.symm_trans_apply,
            Equiv.symm_symm]
          rfl
        | inr b =>
          simp only [Sum.map_inr, alignJoint, typeJoint, Z, SMObject.val, oneVertexVal,
            SMObject.occ]
          rfl
    · next c =>
        cases c with
        | inl i =>
          simp only [Sum.map_inl, alignJoint, typeJoint, Equiv.symm_apply_apply,
            TupleOver.restrict]
          rfl
        | inr b =>
          simp only [Sum.map_inr, alignJoint, typeJoint, Z, TupleOver.restrict,
            SystemArrow.comp, SystemArrow.refl, fA,
            SMObject.val, oneVertexVal, SMObject.occ]
          rfl
  exact hneq (infra_73_sgt_common e e' (infra_73_sgt_restrict_refl _ hExt))

open Classical in
/-- **Mixed-level uniqueness of tied-free extensions, bounds at the level of `A` (proved; step 2
of `infra_72_mixed_level`).** As `infra_72_tied_unique_mixed_rec`, without recursion closure at
the level `μ` of `B`: testing over `B` uses `infra_72_mixed_differing_test`. English: "a competing
type over `B` ... The argument just given identifies it with `q_{B^fr}`." -/
theorem infra_72_mixed_tied_unique
    (P : SingleModelData K) (σ : Cardinal.{u}) (hσ : ℵ₀ ≤ σ)
    {ν μ : Cardinal.{u}} (hν : ν ∈ P.eligible) (hrec : ν ∈ recursionClosedLevels P σ)
    (hσSuccν : Order.succ σ ≤ ν)
    (hμ : μ ∈ P.eligible) (hνμ : ν ≤ μ)
    {A : P.scheme.Object ν hν} {B : P.scheme.Object μ hμ}
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hν A) (P.scheme.asSystem hμ B))
    (hf : P.scheme.permitted (X := A) (Y := B) f)
    (p : TupleOver K oneVertexShape P.scheme hν A) (hpν : p.ν = ν) (hidx : #p.idx ≤ σ)
    (pB1 pB2 : TupleOver K oneVertexShape P.scheme hμ B)
    (eB1 : p.idx ≃ pB1.idx) (eB2 : p.idx ≃ pB2.idx)
    (h1ν : pB1.ν = μ) (h2ν : pB2.ν = μ)
    (hT1 : IsTiedFreeMixed f p pB1 eB1) (hT2 : IsTiedFreeMixed f p pB2 eB2) :
    SameGaloisType pB1 pB2 eB1.symm eB2.symm := by
  classical
  have hσSucc : Order.succ σ ≤ μ := hσSuccν.trans hνμ
  have hσlt : σ < μ := (Order.lt_succ σ).trans_le hσSucc
  have hidx1 : #pB1.idx ≤ σ := by rw [← Cardinal.mk_congr eB1]; exact hidx
  by_contra hneq
  obtain ⟨β, Y, hβ, hnot⟩ :=
    infra_72_mixed_differing_test P σ hσ hμ hσSucc pB1 pB2 eB1.symm eB2.symm h1ν h2ν
      hidx1 (hidx1.trans_lt hσlt) hneq
  apply hnot
  obtain ⟨seq, Y0, hlong, hβτ, hβν, hmv⟩ :=
    infra_72_tied_move_mixed_rec P σ hσ hν hrec hσSuccν hνμ f hf p hpν hidx Y hβ
  have d1 := hT1 seq Y Y0 hlong hβτ hβν hmv
  have d2 := hT2 seq Y Y0 hlong hβτ hβν hmv
  have d := P.scheme.diagram_trans pB1.host p.host pB2.host _ _ _
    (P.scheme.diagram_symm p.host pB1.host _ _ d1) d2
  exact infra_73_diagramEq_of_eq d (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)

open Classical in
/-- **English Lemma 7.2, clause 2 at mixed levels (proved; step 3, assembly).** English: "The
second assertion also holds when `A` is at a smaller eligible level than `B`, provided `(u, c)`
and the required uniform bounds are below the level of `A`." The second assertion: `qB` is the
free extension of `q` (`IsTiedFreeMixed`), and it is isolated relative to `u` by the same
isolating fragment (`pushParams f W`). Bounds at the level `ν` of `A` only (`recursionClosedLevels`
at `ν`, `σ⁺ ≤ ν`, `|q| ≤ σ`); the level `μ` of `B` is only eligible. -/
theorem infra_72_mixed_level
    (P : SingleModelData K) (σ : Cardinal.{u}) (hσ : ℵ₀ ≤ σ)
    {ν μ : Cardinal.{u}} (hν : ν ∈ P.eligible) (hμ : μ ∈ P.eligible) (hνμ : ν ≤ μ)
    (hrec : ν ∈ recursionClosedLevels P σ) (hσSucc : Order.succ σ ≤ ν)
    {A : P.scheme.Object ν hν} {B : P.scheme.Object μ hμ}
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hν A) (P.scheme.asSystem hμ B))
    (hf : P.scheme.permitted (X := A) (Y := B) f)
    (q : TupleOver K oneVertexShape P.scheme hν A)
    (qB : TupleOver K oneVertexShape P.scheme hμ B)
    (eB : q.idx ≃ qB.idx)
    {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
    (hqν : q.ν = ν) (hBν : qB.ν = μ)
    (hidx : #q.idx ≤ σ) (hidxν : #q.idx < ν)
    {wι : Type u} (W : wι → Occurrence K oneVertexShape (P.scheme.asSystem hν A))
    (hW : IsIsolatingFragment q e W)
    (hExt : SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx))
    (hMargTied : IsTiedFreeMixed f (q.marginal e) (qB.marginal (eB.symm.trans e))
      (Equiv.refl uIdx)) :
    IsTiedFreeMixed f q qB eB ∧
      IsIsolatingFragment qB (eB.symm.trans e) (pushParams f W) := by
  classical
  have hσlt : σ < ν := (Order.lt_succ σ).trans_le hσSucc
  refine ⟨infra_72_tied_of_isolated_mixed P σ hσ hν hμ hνμ hrec hσSucc f hf q qB eB e
    hqν hBν.ge hidx hidxν (IsRelativelyIsolated.of_fragment hW) hExt hMargTied, ?_⟩
  refine ⟨hW.1.trans_le hνμ, ?_⟩
  intro q'' e'' hν'' hMargB hDEW
  let qA : TupleOver K oneVertexShape P.scheme hν A := q''.restrict f hf
  -- (a)
  have hMargA := infra_72_marginal_over_A_mixed P σ hσ hν hμ hνμ hrec hσSucc f hf q qB q''
    eB e e'' hqν hBν.ge hν''.ge hidx hMargTied hMargB
  -- (b)
  have hWA : P.scheme.DiagramEq (X := q.host) (Y := qA.host)
      (alignJoint e (typeJoint (p := q) W)) (alignJoint e'' (typeJoint (p := qA) W)) := by
    have d0 := infra_72_ext_align_mixed hνμ f hf q qB eB e hqν hBν hidxν hExt W hW.1
    have d0' := infra_73_diagramEq_of_eq d0 (fun _ => rfl)
      (fun t => (by cases t <;> rfl :
        alignJoint (eB.symm.trans e) (typeJoint (p := qB.restrict f hf) W) t =
        alignJoint (eB.symm.trans e) (typeJoint (p := qB) (pushParams f W)) t))
    have d := P.scheme.diagram_trans q.host qB.host q''.host _ _ _ d0' hDEW
    exact infra_73_diagramEq_of_eq d (fun _ => rfl) (fun t => by cases t <;> rfl)
  -- (c) realize the competitor read over `A` at level `ν`, then isolate
  have hqAidx : #qA.idx < ν := by
    have : #q''.idx = #q.idx := Cardinal.mk_congr (e''.trans e.symm)
    change #q''.idx < ν
    rw [this]; exact hidxν
  obtain ⟨r, er, hrν, hRr⟩ := infra_78_same_level_realization qA hqAidx
  have huidx : #uIdx ≤ #q.idx :=
    Cardinal.mk_le_of_injective (f := fun i : uIdx => e.symm (Sum.inl i))
      (fun a b h => Sum.inl.inj (e.symm.injective h))
  have hMr0 := infra_72_sgt_marginal hRr e''
  have hMr : SameGaloisType (q.marginal e) (r.marginal (er.trans e''))
      (Equiv.refl uIdx) (Equiv.refl uIdx) :=
    infra_612_galois_trans_last_base hMargA hMr0 σ hσ hσlt (huidx.trans hidx) hrν
  have hWr : P.scheme.DiagramEq (X := q.host) (Y := r.host)
      (alignJoint e (typeJoint (p := q) W)) (alignJoint (er.trans e'') (typeJoint (p := r) W)) := by
    have hb : #(qA.idx ⊕ wι) < ν := by
      rw [mk_sum, lift_id, lift_id]
      exact add_lt_of_lt (P.aleph0_le hν) hqAidx hW.1
    have d := infra_78_diagramEq_of_sameGalois hRr W (hb.trans_le (hνμ.trans hν''.ge))
      (by rw [hrν]; exact hb)
    have d1 := infra_73_scheme_comp d (Sum.map e''.symm id)
    have d2 := infra_73_diagramEq_of_eq d1 (xs' := alignJoint e'' (typeJoint (p := qA) W))
      (ys' := alignJoint (er.trans e'') (typeJoint (p := r) W))
      (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)
    exact P.scheme.diagram_trans _ _ _ _ _ _ hWA d2
  have hSameR := hW.2 r (er.trans e'') hrν hMr hWr
  have h12 := infra_73_sgt_uncommon hRr
  have h32 := SameGaloisType.symm (infra_73_sgt_uncommon hSameR)
  have hAq := infra_612_galois_trans_last_base h12 h32 σ hσ hσlt
    (by change #q''.idx ≤ σ; rw [Cardinal.mk_congr (e''.trans e.symm)]; exact hidx) hqν
  have hqA := infra_73_sgt_uncommon (SameGaloisType.symm hAq)
  let eB'' : q.idx ≃ q''.idx := e.trans e''.symm
  have hE : (Equiv.refl q.idx).trans (((Equiv.refl qA.idx).trans er.symm).trans
      (e.trans (er.trans e'').symm).symm).symm = eB'' := by
    ext k
    exact Equiv.apply_symm_apply er _
  have hExt'' : SameGaloisType q (q''.restrict f hf) eB'' (Equiv.refl q''.idx) :=
    cast (congrArg (fun E => SameGaloisType q qA E (Equiv.refl qA.idx)) hE) hqA
  have he'' : eB''.symm.trans e = e'' := by
    ext k
    simp [eB'']
  -- (d)
  have hMargTied'' : IsTiedFreeMixed f (q.marginal e) (q''.marginal (eB''.symm.trans e))
      (Equiv.refl uIdx) := by
    rw [he'']
    exact infra_72_tiedFreeMixed_of_sameGalois hνμ f (q.marginal e)
      (qB.marginal (eB.symm.trans e)) (q''.marginal e'')
      (Equiv.refl uIdx) (Equiv.refl uIdx) (Equiv.refl uIdx)
      hBν.ge hν''.ge (huidx.trans_lt hidxν) hMargTied hMargB
  -- (e)
  have hIso : IsRelativelyIsolated q e := IsRelativelyIsolated.of_fragment hW
  have hT := infra_72_tied_of_isolated_mixed P σ hσ hν hμ hνμ hrec hσSucc f hf q qB eB e
    hqν hBν.ge hidx hidxν hIso hExt hMargTied
  have hT'' := infra_72_tied_of_isolated_mixed P σ hσ hν hμ hνμ hrec hσSucc f hf q q'' eB'' e
    hqν hν''.ge hidx hidxν hIso hExt'' hMargTied''
  have hU := infra_72_mixed_tied_unique P σ hσ hν hrec hσSucc hμ hνμ f hf q hqν hidx
    qB q'' eB eB''
    hBν hν'' hT hT''
  have hU' := infra_73_sgt_equiv_trans hU e
  rw [he''] at hU'
  exact hU'

end
end AEC
