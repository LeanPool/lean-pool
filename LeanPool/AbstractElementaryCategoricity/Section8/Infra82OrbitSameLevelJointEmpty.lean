/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82StepsSupport

/-!
Tied freeness of the mark joint with an empty list. The extra index is empty, so the joint is
the mark reindexed along `bIdx ⊕ ι ≃ bIdx`, and tied freeness transports with the diagrams.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Drop an empty summand from the front of a joint index. -/
def jointEmptyAssoc {bIdx ι β : Type u} [IsEmpty ι] : (bIdx ⊕ ι) ⊕ β ≃ bIdx ⊕ β where
  toFun
    | Sum.inl (Sum.inl k) => Sum.inl k
    | Sum.inl (Sum.inr i) => IsEmpty.elim ‹IsEmpty ι› i
    | Sum.inr j => Sum.inr j
  invFun
    | Sum.inl k => Sum.inl (Sum.inl k)
    | Sum.inr j => Sum.inr j
  left_inv := by
    intro t
    cases t with
    | inl x =>
      cases x with
      | inl _ => rfl
      | inr i => exact IsEmpty.elim ‹IsEmpty ι› i
    | inr _ => rfl
  right_inv := by
    intro t
    cases t with
    | inl _ => rfl
    | inr _ => rfl

theorem infra_82_orbit_same_level_joint_empty {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
      (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (_hR : EligibleSubclass W.eligible R) :
    ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
      M.μ ∈ R →
      AEC.General.IsTiedFreeMixed f.onX
        (asTuple M.incl M.incl_arrow M.b)
        (asTuple N.incl N.incl_arrow (fun k => N.b (f.markMap k)))
        (Equiv.refl M.bIdx) →
      ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
        IsEmpty ι →
        AEC.General.IsTiedFreeMixed f.onX
          (asTuple M.incl M.incl_arrow (seqJoint M.b t₁))
          (asTuple N.incl N.incl_arrow
            (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₁ i))))
          (Equiv.refl (M.bIdx ⊕ ι)) := by
  classical
  intro M N f _hMR hMark ι t₁ _hι hE
  have : IsEmpty ι := hE
  let q := asTuple M.incl M.incl_arrow M.b
  let qB := asTuple N.incl N.incl_arrow (fun k => N.b (f.markMap k))
  let qj := asTuple M.incl M.incl_arrow (seqJoint M.b t₁)
  let qjB := asTuple N.incl N.incl_arrow
    (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₁ i)))
  intro seq β Z Z0 hlong hβτ hβ hmove
  let φ : (M.bIdx ⊕ ι) ⊕ β ≃ M.bIdx ⊕ β := jointEmptyAssoc
  let familyMark : seq.κIndex → M.bIdx → Occurrence K S (W.asSystem M.hμ M.X) :=
    fun i k => seq.family i (Sum.inl k)
  have hcard : #(seq.κIndex × M.bIdx) < M.μ := by
    rw [← Cardinal.mk_congr (Equiv.prodCongr (Equiv.refl seq.κIndex) (Equiv.sumEmpty M.bIdx ι))]
    exact seq.concat_bounded
  have hTJ : ∀ (U : β → Occurrence K S (W.asSystem M.hμ M.X)) (t),
      typeJoint (p := qj) U t = typeJoint (p := q) U (φ t) := by
    intro U t
    cases t with
    | inl x =>
      cases x with
      | inl _ => rfl
      | inr i => exact IsEmpty.elim hE i
    | inr _ => rfl
  have hSJeq : ∀ (v : (M.bIdx ⊕ ι) → Occurrence K S (W.asSystem M.hμ M.X))
      (U : β → Occurrence K S (W.asSystem M.hμ M.X)) (t),
      seqJoint v U t = seqJoint (fun k => v (Sum.inl k)) U (φ t) := by
    intro v U t
    cases t with
    | inl x =>
      cases x with
      | inl _ => rfl
      | inr i => exact IsEmpty.elim hE i
    | inr _ => rfl
  let seqM : ApproximationSequence q :=
    { τ := seq.τ
      κIndex := seq.κIndex
      family := familyMark
      concat_bounded := hcard
      few_exceptions := by
        intro γ U hγ
        let φγ : (M.bIdx ⊕ ι) ⊕ γ ≃ M.bIdx ⊕ γ := jointEmptyAssoc
        have hbad : ∀ i,
            (¬ W.DiagramEq (X := q.host) (Y := M.X)
              (typeJoint (p := q) U) (seqJoint (familyMark i) U)) ↔
            (¬ W.DiagramEq (X := qj.host) (Y := M.X)
              (typeJoint (p := qj) U) (seqJoint (seq.family i) U)) := by
          intro i
          have hL : typeJoint (p := qj) U = fun t => typeJoint (p := q) U (φγ t) := by
            funext t
            cases t with
            | inl x =>
              cases x with
              | inl _ => rfl
              | inr j => exact IsEmpty.elim hE j
            | inr _ => rfl
          have hR : seqJoint (seq.family i) U =
              fun t => seqJoint (familyMark i) U (φγ t) := by
            funext t
            cases t with
            | inl x =>
              cases x with
              | inl _ => rfl
              | inr j => exact IsEmpty.elim hE j
            | inr _ => rfl
          have hre := W.diagram_reindex q.host M.X φγ.symm
            (typeJoint (p := q) U) (seqJoint (familyMark i) U)
          simp only [Equiv.symm_symm] at hre
          rw [← hL, ← hR] at hre
          exact not_congr hre
        have hset := congrArg (fun r : seq.κIndex → Prop => {i // r i})
          (funext fun i => propext (hbad i))
        exact hset.symm ▸ seq.few_exceptions U hγ }
  have hmoveM : AEC.General.infra78IsMoveMixed f.onX seqM Z Z0 := by
    intro i
    have hL : seqJoint (seq.family i) Z0 = fun t => seqJoint (familyMark i) Z0 (φ t) :=
      funext fun t => hSJeq (seq.family i) Z0 t
    have hR : seqJoint
        (fun j => ⟨(seq.family i j).1, f.onX.onVertex (seq.family i j).1 (seq.family i j).2⟩) Z =
        fun t => seqJoint
          (fun k => ⟨(familyMark i k).1, f.onX.onVertex (familyMark i k).1 (familyMark i k).2⟩)
          Z (φ t) := by
      funext t
      cases t with
      | inl x =>
        cases x with
        | inl _ => rfl
        | inr j => exact IsEmpty.elim hE j
      | inr _ => rfl
    have hD := W.diagram_reindex M.X N.X φ.symm
      (seqJoint (familyMark i) Z0)
      (seqJoint (fun k =>
        ⟨(familyMark i k).1, f.onX.onVertex (familyMark i k).1 (familyMark i k).2⟩) Z)
    simp only [Equiv.symm_symm] at hD
    rw [← hL, ← hR] at hD
    exact hD.mpr (hmove i)
  have hM := hMark seqM Z Z0 hlong hβτ hβ hmoveM
  have hLJ : typeJoint (p := qj) Z0 = fun t => typeJoint (p := q) Z0 (φ t) :=
    funext fun t => hTJ Z0 t
  have hRJ : AEC.General.infra612Anchored (Equiv.refl (M.bIdx ⊕ ι)) qjB.incl qjB.val Z =
      fun t => AEC.General.infra612Anchored (Equiv.refl M.bIdx) qB.incl qB.val Z (φ t) := by
    funext t
    cases t with
    | inl x =>
      cases x with
      | inl _ => rfl
      | inr j => exact IsEmpty.elim hE j
    | inr _ => rfl
  have hD := W.diagram_reindex q.host qB.host φ.symm
    (typeJoint (p := q) Z0)
    (AEC.General.infra612Anchored (Equiv.refl M.bIdx) qB.incl qB.val Z)
  simp only [Equiv.symm_symm] at hD
  rw [← hLJ, ← hRJ] at hD
  exact hD.mp hM

end
end AEC
