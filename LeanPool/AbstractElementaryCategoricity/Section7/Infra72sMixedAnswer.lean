/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TiedOfIsolatedScheme

/-!
- result: Lemma 7.2 (second assertion, mixed-level form), arbitrary working scheme
- step: the answer computed in the level-ν sections is the answer in the host of qB
- excerpt: aec.tex 2850 "In the mixed-level case, perform these comparisons at the uniform test
  bound below the source level. Mixed realization supplies the required sections, and the same
  argument applies to those diagrams."
- note: piece of `infra_72s_tied_of_isolated_mixed`; scheme form of the last step (`ans`, `d`,
  `d2`) of the single-model `infra_72_tied_of_isolated_mixed`. Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Lemma 7.2 mixed, the answer carried back.** With the sections `A → B₀ → B` and
`C → host(qB)` of `infra_72s_mixed_ext`, the anchored joint of the tuple `val'` of `C` with a
query `Z₁` of `B₀` has the diagram of the anchored joint of `qB` with the pushed query `Z`. -/
theorem infra_72s_mixed_answer {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A B₀ C : W.Object ν hν} {B : W.Object μ hμ}
    (j : SystemArrow K S (W.asSystem hν B₀) (W.asSystem hμ B))
    (q : TupleOver K S W hν A) (qB : TupleOver K S W hμ B) (eB : q.idx ≃ qB.idx)
    (hidx : #q.idx < ν) (hBν : ν ≤ qB.ν)
    (jC : SystemArrow K S (W.asSystem hν C) (W.asSystem qB.hν qB.host))
    (hjC : W.permitted (X := C) (Y := qB.host) jC)
    (inc' : SystemArrow K S (W.asSystem hν B₀) (W.asSystem hν C))
    (hsq : inc'.comp jC = j.comp qB.incl)
    (val' : qB.idx → Occurrence K S (W.asSystem hν C))
    (hval : ∀ k, jC.mapOcc (val' k) = qB.val k)
    {ι : Type u} (hι : #ι < ν)
    (Z : ι → Occurrence K S (W.asSystem hμ B))
    (Z₁ : ι → Occurrence K S (W.asSystem hν B₀))
    (hZ : ∀ k, j.mapOcc (Z₁ k) = Z k)
    (Z0 : ι → Occurrence K S (W.asSystem hν A))
    (ans : W.DiagramEq (X := q.host) (Y := C) (typeJoint (p := q) Z0)
      (General.infra612Anchored eB inc' val' Z₁)) :
    W.DiagramEq (X := q.host) (Y := qB.host) (typeJoint (p := q) Z0)
      (General.infra612Anchored eB qB.incl qB.val Z) := by
  have hcard : #(q.idx ⊕ ι) < ν := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (W.eligible_infinite ν hν) hidx hι
  have hp := W.diagram_preserved C qB.host jC hjC
    (General.infra612Anchored eB inc' val' Z₁) hcard (hcard.trans_le hBν)
  have hpush : (fun t => (⟨(General.infra612Anchored eB inc' val' Z₁ t).1,
      jC.onVertex _ (General.infra612Anchored eB inc' val' Z₁ t).2⟩ :
        Occurrence K S (W.asSystem qB.hν qB.host))) =
      General.infra612Anchored eB qB.incl qB.val Z := by
    funext t
    rcases t with k | k
    · exact hval (eB k)
    · have hs := DFunLike.congr_fun (congrArg (fun g => g.onVertex (Z₁ k).1) hsq) (Z₁ k).2
      change _ = (⟨(Z k).1, qB.incl.onVertex (Z k).1 (Z k).2⟩ :
        Occurrence K S (W.asSystem qB.hν qB.host))
      rw [← hZ k]
      exact congrArg (fun y => (⟨(Z₁ k).1, y⟩ : Occurrence K S (W.asSystem qB.hν qB.host))) hs
  rw [hpush] at hp
  exact W.diagram_trans _ _ _ _ _ _ ans hp

end
end AEC
