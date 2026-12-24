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
- step: a query from B is read in a level-ν section B₀ of B containing it
- excerpt: aec.tex 2850 "In the mixed-level case, perform these comparisons at the uniform test
  bound below the source level. Mixed realization supplies the required sections, and the same
  argument applies to those diagrams."
- note: piece of `infra_72s_tied_of_isolated_mixed`; scheme form of the step `hmv0` of the
  single-model `infra_72_tied_of_isolated_mixed`. Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Lemma 7.2 mixed, a sequence-move read in a section.** If `f = f₀ ≫ j` with `B₀` at the
level `ν` of `A` and the query `Z` of `B` comes from `Z₁` in `B₀`, a mixed sequence-move of `Z`
along `f` is a sequence-move of `Z₁` along `f₀`. -/
theorem infra_72s_mixed_move {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    (hνμ : ν ≤ μ) {A B₀ : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (f₀ : SystemArrow K S (W.asSystem hν A) (W.asSystem hν B₀))
    (j : SystemArrow K S (W.asSystem hν B₀) (W.asSystem hμ B))
    (hj : W.permitted (X := B₀) (Y := B) j)
    (hcomp : f₀.comp j = f)
    {q : TupleOver K S W hν A} (hidx : #q.idx < ν) (seq : ApproximationSequence q)
    {ι : Type u} (hι : #ι < ν)
    (Z : ι → Occurrence K S (W.asSystem hμ B))
    (Z₁ : ι → Occurrence K S (W.asSystem hν B₀))
    (hZ : ∀ k, j.mapOcc (Z₁ k) = Z k)
    (Z0 : ι → Occurrence K S (W.asSystem hν A))
    (hmove : General.infra78IsMoveMixed f seq Z Z0) :
    General.infra78IsMoveMixed f₀ seq Z₁ Z0 := by
  intro i
  have hcard : #(q.idx ⊕ ι) < ν := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (W.eligible_infinite ν hν) hidx hι
  have hp := W.diagram_preserved B₀ B j hj
    (seqJoint (fun k => ⟨(seq.family i k).1, f₀.onVertex (seq.family i k).1
      (seq.family i k).2⟩) Z₁) hcard (hcard.trans_le hνμ)
  have hpush : (fun t => (⟨(seqJoint (fun k => ⟨(seq.family i k).1, f₀.onVertex (seq.family i k).1
      (seq.family i k).2⟩) Z₁ t).1, j.onVertex _ (seqJoint (fun k => ⟨(seq.family i k).1,
      f₀.onVertex (seq.family i k).1 (seq.family i k).2⟩) Z₁ t).2⟩ :
        Occurrence K S (W.asSystem hμ B))) =
      seqJoint (fun k => ⟨(seq.family i k).1, f.onVertex (seq.family i k).1
        (seq.family i k).2⟩) Z := by
    funext t
    rcases t with k | k
    · rw [← hcomp]; rfl
    · exact hZ k
  rw [hpush] at hp
  exact W.diagram_trans _ _ _ _ _ _ (hmove i) (W.diagram_symm _ _ _ _ hp)

end
end AEC
