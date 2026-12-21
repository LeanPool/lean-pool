/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.RelativeIsolation
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralVocabulary

/-!
If the complementary index is empty, a tuple is its marginal. Tied freeness of the marginal
is tied freeness of the tuple, up to that reindexing.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_72_tiedFree_of_marginal_empty {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    {q : TupleOver K S W hν A} {qB : TupleOver K S W hμ B}
    (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} [IsEmpty cIdx]
    (e : q.idx ≃ uIdx ⊕ cIdx) :
    AEC.General.IsTiedFreeMixed f (q.marginal e)
        (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx) →
      AEC.General.IsTiedFreeMixed f q qB eB := by
  classical
  intro hMarg
  unfold TupleOver.marginal at hMarg
  let φ : q.idx ≃ uIdx := e.trans (Equiv.sumEmpty uIdx cIdx)
  have hφ (k : uIdx) : φ.symm k = e.symm (Sum.inl k) := by
    simp [φ, Equiv.sumEmpty]
  intro seq ι Z Z0 hlong hιτ hιν hmove
  let qu : TupleOver K S W hν A :=
    { ν := q.ν, hν := q.hν, host := q.host, incl := q.incl, incl_arrow := q.incl_arrow,
      idx := uIdx, val := fun k => q.val (e.symm (Sum.inl k)) }
  let quB : TupleOver K S W hμ B :=
    { ν := qB.ν, hν := qB.hν, host := qB.host, incl := qB.incl, incl_arrow := qB.incl_arrow,
      idx := uIdx, val := fun k => qB.val ((eB.symm.trans e).symm (Sum.inl k)) }
  have hMarg' : AEC.General.IsTiedFreeMixed f qu quB (Equiv.refl uIdx) := by
    convert hMarg
  let pull (β : Type u) : q.idx ⊕ β ≃ uIdx ⊕ β :=
    { toFun
        | Sum.inl i => Sum.inl (φ i)
        | Sum.inr j => Sum.inr j
      invFun
        | Sum.inl k => Sum.inl (φ.symm k)
        | Sum.inr j => Sum.inr j
      left_inv := by
        intro t
        cases t with
        | inl i => simp [Equiv.symm_apply_apply]
        | inr _ => rfl
      right_inv := by
        intro t
        cases t with
        | inl k => simp [Equiv.apply_symm_apply]
        | inr _ => rfl }
  let familyM : seq.κIndex → uIdx → Occurrence K S (W.asSystem hν A) :=
    fun i k => seq.family i (φ.symm k)
  have hcard : #(seq.κIndex × uIdx) < ν := by
    rw [Cardinal.mk_congr (Equiv.prodCongr (Equiv.refl seq.κIndex) φ.symm)]
    exact seq.concat_bounded
  let seqM : ApproximationSequence qu :=
    { τ := seq.τ
      κIndex := seq.κIndex
      family := familyM
      concat_bounded := hcard
      few_exceptions := by
        intro β U hβ
        let ψβ := pull β
        have hbad : ∀ i,
            (¬ W.DiagramEq (X := qu.host) (Y := A)
              (typeJoint (p := qu) U) (seqJoint (familyM i) U)) ↔
            (¬ W.DiagramEq (X := q.host) (Y := A)
              (typeJoint (p := q) U) (seqJoint (seq.family i) U)) := by
          intro i
          have hL : typeJoint (p := qu) U = fun t => typeJoint (p := q) U (ψβ.symm t) := by
            funext t
            cases t with
            | inl k =>
              change q.val (e.symm (Sum.inl k)) = q.val (φ.symm k)
              rw [hφ]
            | inr _ => rfl
          have hR : seqJoint (familyM i) U =
              fun t => seqJoint (seq.family i) U (ψβ.symm t) := by
            funext t
            cases t with
            | inl k => rfl
            | inr _ => rfl
          have hre := W.diagram_reindex q.host A ψβ
            (typeJoint (p := q) U) (seqJoint (seq.family i) U)
          rw [← hL, ← hR] at hre
          exact (not_congr hre).symm
        have hset := congrArg (fun r : seq.κIndex → Prop => {i // r i})
          (funext fun i => propext (hbad i))
        exact hset.symm ▸ seq.few_exceptions U hβ }
  have hmoveM : AEC.General.infra78IsMoveMixed f seqM Z Z0 := by
    intro i
    let ψ := pull ι
    have hL : seqJoint (seq.family i) Z0 = fun t => seqJoint (familyM i) Z0 (ψ t) := by
      funext t
      cases t with
      | inl k =>
        change seq.family i k = seq.family i (φ.symm (φ k))
        rw [Equiv.symm_apply_apply]
      | inr _ => rfl
    have hR :
        seqJoint (fun j => ⟨(seq.family i j).1,
            f.onVertex (seq.family i j).1 (seq.family i j).2⟩) Z =
        fun t => seqJoint (fun k => ⟨(familyM i k).1,
            f.onVertex (familyM i k).1 (familyM i k).2⟩) Z (ψ t) := by
      funext t
      cases t with
      | inl k =>
        change (⟨(seq.family i k).1, f.onVertex (seq.family i k).1 (seq.family i k).2⟩ :
            Occurrence K S (W.asSystem hμ B)) =
          ⟨(seq.family i (φ.symm (φ k))).1,
            f.onVertex (seq.family i (φ.symm (φ k))).1 (seq.family i (φ.symm (φ k))).2⟩
        rw [Equiv.symm_apply_apply]
      | inr _ => rfl
    have hD := (W.diagram_reindex A B ψ (seqJoint (seq.family i) Z0)
      (seqJoint (fun j => ⟨(seq.family i j).1,
        f.onVertex (seq.family i j).1 (seq.family i j).2⟩) Z)).mp (hmove i)
    have hLsym : (fun t => seqJoint (seq.family i) Z0 (ψ.symm t)) =
        seqJoint (familyM i) Z0 := by
      funext t
      simpa [Equiv.apply_symm_apply] using congrFun hL (ψ.symm t)
    have hRsym : (fun t => seqJoint (fun j => ⟨(seq.family i j).1,
        f.onVertex (seq.family i j).1 (seq.family i j).2⟩) Z (ψ.symm t)) =
        seqJoint (fun k => ⟨(familyM i k).1,
          f.onVertex (familyM i k).1 (familyM i k).2⟩) Z := by
      funext t
      simpa [Equiv.apply_symm_apply] using congrFun hR (ψ.symm t)
    rw [hLsym, hRsym] at hD
    have hfam : seqM.family i = familyM i := rfl
    simpa [hfam] using hD
  have hM := hMarg' seqM Z Z0 hlong hιτ hιν hmoveM
  let ψ := pull ι
  have hLJ : typeJoint (p := qu) Z0 = fun t => typeJoint (p := q) Z0 (ψ.symm t) := by
    funext t
    cases t with
    | inl k =>
      change q.val (e.symm (Sum.inl k)) = q.val (φ.symm k)
      rw [hφ]
    | inr _ => rfl
  have hRJ : AEC.General.infra612Anchored (Equiv.refl uIdx) quB.incl quB.val Z =
      fun t => AEC.General.infra612Anchored eB qB.incl qB.val Z (ψ.symm t) := by
    funext t
    cases t with
    | inl k =>
      change quB.val k = qB.val (eB (φ.symm k))
      change qB.val ((eB.symm.trans e).symm (Sum.inl k)) = qB.val (eB (φ.symm k))
      rw [show (eB.symm.trans e).symm (Sum.inl k) = eB (e.symm (Sum.inl k)) from rfl, hφ]
    | inr _ => rfl
  have hD := W.diagram_reindex q.host qB.host ψ (typeJoint (p := q) Z0)
    (AEC.General.infra612Anchored eB qB.incl qB.val Z)
  rw [← hLJ, ← hRJ] at hD
  exact hD.mpr hM

end
end AEC
