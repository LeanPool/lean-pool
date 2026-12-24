/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.BlockRestriction
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TestingTail

/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: a block-moved test has the same answer
- excerpt: aec.tex 2872 "Move every position of the test lying in J into the initial χ^+ part of J,
  preserving the order and equality pattern of the test ... Leave the positions outside J
  unchanged. No
  position of either candidate separates the interior of J, so the move preserves the natural
  diagram with
  either candidate."
- note: piece of `infra_73s_br_core`; port of `infra_73_moved_answer` / `infra_73_moved_pattern`
  (BlockRestriction.lean): the order-pattern step is `General.NaturalPresentation.natDiag_pattern`
  (Definition 5.2(3) "they depend only on labels and the order and equality pattern of all
  positions used")
  in the placement order J', in place of `SameNaturalDiagram`. Not an interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Prop 7.3, block restriction: q answers a test and its block-moved copy alike (any scheme).**
-/
theorem infra_73s_br_moved {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {R : Set Cardinal.{u}} (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {Bk M : Type u} [LinearOrder Bk] [LinearOrder M] [Nonempty (Bk ×ₗ M)]
    [Fact (IsPadded (Bk ×ₗ M))] (hI : #(Bk ×ₗ M) = μ) {A : W.Object μ hμ}
    (ψ : SystemArrow K S (W.asSystem hμ (tail.N.pres hμ (Bk ×ₗ M) hI)) (W.asSystem hμ A))
    (q : TupleOver K S W hμ A)
    {J' : Type u} [LinearOrder J'] [Nonempty J'] [Fact (IsPadded J')] (hJ' : #J' = μ)
    (slot : Bk ×ₗ M ↪o J')
    (z : q.idx → SupportTerm (General.SigLab tail.fs) (General.sigArity tail.fs) J')
    {χ : Cardinal.{u}}
    (hz : ∀ {β : Type u} (_ : #β ≤ χ)
      (p : β → Occurrence K S (W.asSystem hμ (tail.N.pres hμ (Bk ×ₗ M) hI))),
      W.DiagramEq (X := q.host) (Y := tail.N.pres hμ J' hJ')
        (Sum.elim q.val (fun b => General.occMap (SystemArrow.comp ψ q.incl) (p b)))
        (Sum.elim (fun a => tail.N.occ hμ J' hJ' (z a))
          (fun b => (tail.N.atLevel hμ).pushOcc slot hI hJ' (p b))))
    (b : Bk) (hclean : ∀ a k, ¬ Infra73MeetsBlock slot ((z a).pos k) b)
    (mv : Bk ×ₗ M → Bk ×ₗ M) (T : Set (Bk ×ₗ M)) (hmono : StrictMonoOn mv T)
    (hout : ∀ x ∈ T, (ofLex x).1 ≠ b → mv x = x)
    (hin : ∀ x ∈ T, (ofLex x).1 = b → (ofLex (mv x)).1 = b)
    {β : Type u} (hβ : #β ≤ χ) (hlen : #(q.idx ⊕ β) < μ)
    (s : β → SupportTerm (General.SigLab tail.fs) (General.sigArity tail.fs) (Bk ×ₗ M))
    (hs : ∀ j k, (s j).pos k ∈ T) :
    W.DiagramEq (X := q.host) (Y := q.host)
      (typeJoint (p := q) (fun j => General.occMap ψ (tail.N.occ hμ (Bk ×ₗ M) hI (s j))))
      (typeJoint (p := q) (fun j => General.occMap ψ (tail.N.occ hμ (Bk ×ₗ M) hI
        (infra73MoveTerm mv T hmono (s j) (hs j))))) := by
  classical
  let mT : β → SupportTerm (General.SigLab tail.fs) (General.sigArity tail.fs) (Bk ×ₗ M) :=
    fun j => infra73MoveTerm mv T hmono (s j) (hs j)
  let p1 : β → Occurrence K S (W.asSystem hμ (tail.N.pres hμ (Bk ×ₗ M) hI)) :=
    fun j => tail.N.occ hμ (Bk ×ₗ M) hI (s j)
  let p2 : β → Occurrence K S (W.asSystem hμ (tail.N.pres hμ (Bk ×ₗ M) hI)) :=
    fun j => tail.N.occ hμ (Bk ×ₗ M) hI (mT j)
  have h1 := hz hβ p1
  have h2 := hz hβ p2
  have hpush : ∀ t : SupportTerm (General.SigLab tail.fs) (General.sigArity tail.fs) (Bk ×ₗ M),
      (tail.N.atLevel hμ).pushOcc slot hI hJ' (tail.N.occ hμ (Bk ×ₗ M) hI t) =
        tail.N.occ hμ J' hJ' (SupportTerm.along slot t) := by
    intro t
    exact (tail.N.atLevel hμ).pushOcc_term slot hI hJ' t.label.1 (General.sigTerm t)
  -- the order pattern: no placement position meets block `b`
  have hzc : ∀ a (k : Fin (General.sigArity tail.fs (z a).label)) (p : Bk ×ₗ M), p ∈ T →
      ((z a).pos k < slot p ↔ (z a).pos k < slot (mv p)) ∧
        (slot p < (z a).pos k ↔ slot (mv p) < (z a).pos k) := by
    intro a k p hp
    by_cases hpb : (ofLex p).1 = b
    · have hq := hin p hp hpb
      have e1 : p = toLex (b, (ofLex p).2) := by rw [← hpb]; rfl
      have e2 : mv p = toLex (b, (ofLex (mv p)).2) := by rw [← hq]; rfl
      have h := infra_73_not_meets slot _ b (hclean a k) (ofLex p).2 (ofLex (mv p)).2
      rw [← e1, ← e2] at h
      exact h
    · rw [hout p hp hpb]
      exact ⟨Iff.rfl, Iff.rfl⟩
  let t1 : q.idx ⊕ β → SupportTerm (General.SigLab tail.fs) (General.sigArity tail.fs) J' :=
    Sum.elim z (fun j => SupportTerm.along slot (s j))
  let t2 : q.idx ⊕ β → SupportTerm (General.SigLab tail.fs) (General.sigArity tail.fs) J' :=
    Sum.elim z (fun j => SupportTerm.along slot (mT j))
  have hnat : tail.N.NatDiag t1 t2 := by
    refine tail.N.natDiag_pattern t1 t2 (fun c => by cases c <;> rfl) ?_
    intro c d k l hk hl hk' hl'
    cases c with
    | inl a =>
      cases d with
      | inl a' => exact Iff.rfl
      | inr j => exact (hzc a ⟨k, hk⟩ _ (hs j _)).1
    | inr j =>
      cases d with
      | inl a => exact (hzc a ⟨l, hl⟩ _ (hs j _)).2
      | inr j' =>
        change slot ((s j).pos ⟨k, hk⟩) < slot ((s j').pos ⟨l, hl⟩) ↔
          slot (mv ((s j).pos ⟨k, hk'⟩)) < slot (mv ((s j').pos ⟨l, hl'⟩))
        rw [slot.lt_iff_lt, slot.lt_iff_lt]
        exact (hmono.lt_iff_lt (hs j _) (hs j' _)).symm
  have hkey := hnat hμ hμ J' J' hJ' hJ' hlen hlen (OrderIso.refl J').toOrderEmbedding
    (OrderIso.refl J').toOrderEmbedding
  simp only [SupportTerm.along_refl] at hkey
  have r1 : (fun c => tail.N.occ hμ J' hJ' (t1 c)) = Sum.elim (fun a => tail.N.occ hμ J' hJ' (z a))
      (fun b => (tail.N.atLevel hμ).pushOcc slot hI hJ' (p1 b)) := by
    funext c; cases c with
    | inl a => rfl
    | inr j => exact (hpush (s j)).symm
  have r2 : (fun c => tail.N.occ hμ J' hJ' (t2 c)) = Sum.elim (fun a => tail.N.occ hμ J' hJ' (z a))
      (fun b => (tail.N.atLevel hμ).pushOcc slot hI hJ' (p2 b)) := by
    funext c; cases c with
    | inl a => rfl
    | inr j => exact (hpush (mT j)).symm
  rw [r1, r2] at hkey
  have hc := W.diagram_trans _ _ _ _ _ _ h1
    (W.diagram_trans _ _ _ _ _ _ hkey (W.diagram_symm _ _ _ _ h2))
  convert hc using 1 <;> funext c <;> cases c <;> rfl

end
end AEC
