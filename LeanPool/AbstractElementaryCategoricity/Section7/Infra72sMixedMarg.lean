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
- step: the hypothesis tp(u/B) = tp(u/A)_{B^fr} read in the level-ν sections
- excerpt: aec.tex 2850 "In the mixed-level case, perform these comparisons at the uniform test
  bound below the source level. Mixed realization supplies the required sections, and the same
  argument applies to those diagrams."
- note: piece of `infra_72s_tied_of_isolated_mixed`; scheme form of
  `infra_72_tiedFree_restrict_factor` composed with the level-ν realization (`hMT` of the
  single-model `infra_72_tied_of_isolated_mixed`). Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Lemma 7.2 mixed, the marginal hypothesis in the sections.** With the sections
`A → B₀ → B` and `C → host(qB)` of `infra_72s_mixed_ext`, if the `u`-marginal of `qB` is a mixed
tied-free extension of that of `q` along `f`, the `u`-marginal of the tuple `val'` of `C` over
`B₀` is a same-level tied-free extension of that of `q` along `f₀`. -/
theorem infra_72s_mixed_marg {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    (hνμ : ν ≤ μ) {A B₀ C : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (f₀ : SystemArrow K S (W.asSystem hν A) (W.asSystem hν B₀))
    (j : SystemArrow K S (W.asSystem hν B₀) (W.asSystem hμ B))
    (hj : W.permitted (X := B₀) (Y := B) j)
    (hcomp : f₀.comp j = f)
    (q : TupleOver K S W hν A) (qB : TupleOver K S W hμ B) (eB : q.idx ≃ qB.idx)
    {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
    (huν : #uIdx < ν) (hBν : ν ≤ qB.ν)
    (jC : SystemArrow K S (W.asSystem hν C) (W.asSystem qB.hν qB.host))
    (hjC : W.permitted (X := C) (Y := qB.host) jC)
    (inc' : SystemArrow K S (W.asSystem hν B₀) (W.asSystem hν C))
    (hinc' : W.permitted (X := B₀) (Y := C) inc')
    (hsq : inc'.comp jC = j.comp qB.incl)
    (val' : qB.idx → Occurrence K S (W.asSystem hν C))
    (hval : ∀ k, jC.mapOcc (val' k) = qB.val k)
    (hMarg : General.IsTiedFreeMixed f (q.marginal e)
      (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx)) :
    General.IsTiedFreeMixed f₀ (q.marginal e)
      ((⟨ν, hν, C, inc', hinc', qB.idx, val'⟩ : TupleOver K S W hν B₀).marginal
        (eB.symm.trans e)) (Equiv.refl uIdx) := by
  intro seq ι Z Z0 hlong hιτ hιν hmv
  have hcard : #(uIdx ⊕ ι) < ν := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (W.eligible_infinite ν hν) huν hιν
  have hmv' : General.infra78IsMoveMixed f seq (General.pushParams j Z) Z0 := by
    intro i
    have hp := W.diagram_preserved B₀ B j hj
      (seqJoint (fun k => ⟨(seq.family i k).1, f₀.onVertex (seq.family i k).1
        (seq.family i k).2⟩) Z) hcard (hcard.trans_le hνμ)
    have hpush : (fun t => (⟨(seqJoint (fun k => ⟨(seq.family i k).1,
        f₀.onVertex (seq.family i k).1 (seq.family i k).2⟩) Z t).1,
        j.onVertex _ (seqJoint (fun k => ⟨(seq.family i k).1,
        f₀.onVertex (seq.family i k).1 (seq.family i k).2⟩) Z t).2⟩ :
          Occurrence K S (W.asSystem hμ B))) =
        seqJoint (fun k => ⟨(seq.family i k).1, f.onVertex (seq.family i k).1
          (seq.family i k).2⟩) (General.pushParams j Z) := by
      funext t
      rcases t with k | k
      · rw [← hcomp]; rfl
      · rfl
    rw [hpush] at hp
    exact W.diagram_trans _ _ _ _ _ _ (hmv i) hp
  have d1 := hMarg seq (General.pushParams j Z) Z0 hlong hιτ hιν hmv'
  have hp := W.diagram_preserved C qB.host jC hjC
    (General.infra612Anchored (Equiv.refl uIdx) inc'
      (fun i => val' ((eB.symm.trans e).symm (Sum.inl i))) Z) hcard (hcard.trans_le hBν)
  have hpush : (fun t => (⟨(General.infra612Anchored (Equiv.refl uIdx) inc'
      (fun i => val' ((eB.symm.trans e).symm (Sum.inl i))) Z t).1,
      jC.onVertex _ (General.infra612Anchored (Equiv.refl uIdx) inc'
      (fun i => val' ((eB.symm.trans e).symm (Sum.inl i))) Z t).2⟩ :
        Occurrence K S (W.asSystem qB.hν qB.host))) =
      General.infra612Anchored (Equiv.refl uIdx) qB.incl
        (fun i => qB.val ((eB.symm.trans e).symm (Sum.inl i))) (General.pushParams j Z) := by
    funext t
    rcases t with k | k
    · exact hval _
    · have hs := DFunLike.congr_fun (congrArg (fun g => g.onVertex (Z k).1) hsq) (Z k).2
      exact congrArg (fun y => (⟨(Z k).1, y⟩ : Occurrence K S (W.asSystem qB.hν qB.host))) hs
  rw [hpush] at hp
  exact W.diagram_trans _ _ _ _ _ _ d1 (W.diagram_symm _ _ _ _ hp)

end
end AEC
