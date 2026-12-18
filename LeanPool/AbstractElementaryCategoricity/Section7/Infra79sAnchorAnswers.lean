/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: the same approximation answers hold for a second arrow agreeing on the anchors
- excerpt: aec.tex 3026 "The retained anchors and bounded diagram homogeneity identify its marginal
  with the original p by an isomorphism A' ≃ X. Transport gives the required object over X."
- note: piece of `infra_79s_identify`; general form of infra_78_anchor_answers.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Same approximation answers: a second arrow `j : X → B` agreeing with `ι` on the anchors of an
approximation sequence of `q ↾ ι` gives `q ↾ j` the small-test diagrams of `q ↾ ι`, when `q` is
tied free over `X` along `ι`. -/
theorem infra_79s_anchor_answers {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {X : W.Object ν hν} {B : W.Object μ hμ}
    (ι j : SystemArrow K S (W.asSystem hν X) (W.asSystem hμ B))
    (hι : W.permitted (X := X) (Y := B) ι) (hj : W.permitted (X := X) (Y := B) j)
    (q : TupleOver K S W hμ B)
    (hT : General.IsTiedFreeMixed ι (q.restrict ι hι) q (Equiv.refl _))
    (seq : ApproximationSequence (q.restrict ι hι))
    (hagree : ∀ i k, (⟨(seq.family i k).1, ι.onVertex (seq.family i k).1 (seq.family i k).2⟩ :
      Occurrence K S (W.asSystem hμ B)) =
      ⟨(seq.family i k).1, j.onVertex (seq.family i k).1 (seq.family i k).2⟩)
    (hidx : #q.idx < ν) (hνμ : ν ≤ μ) (hlen : seq.τ + ℵ₀ < #seq.κIndex) {β : Type u}
    (Z0 : β → Occurrence K S (W.asSystem hν X)) (hβτ : #β ≤ seq.τ) (hβν : #β < ν) :
    W.DiagramEq (X := q.host) (Y := q.host)
      (typeJoint (p := q.restrict ι hι) Z0) (typeJoint (p := q.restrict j hj) Z0) := by
  classical
  have hν0 : ℵ₀ ≤ ν := W.eligible_infinite ν hν
  have hsz : #(q.idx ⊕ β) < ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hν0 hidx hβν
  let Z' : β → Occurrence K S (W.asSystem hμ B) :=
    fun x => ⟨(Z0 x).1, j.onVertex (Z0 x).1 (Z0 x).2⟩
  have hmove : General.infra78IsMoveMixed ι seq Z' Z0 := by
    intro i
    have hp := W.diagram_preserved X B j hj (seqJoint (seq.family i) Z0) hsz (hsz.trans_le hνμ)
    convert hp using 1
    funext t
    rcases t with k | x
    · exact hagree i k
    · rfl
  have d := hT seq Z' Z0 hlen hβτ hβν hmove
  have e : General.infra612Anchored (Equiv.refl (q.restrict ι hι).idx) q.incl q.val Z' =
      typeJoint (p := q.restrict j hj) Z0 := by
    funext t
    rcases t with k | x <;> rfl
  exact e ▸ d

end
end AEC
