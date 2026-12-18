/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralVocabulary
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra613sTrans

/-!
- result: Lemma 7.2 (mixed-level form)
- source: source/openai-tex/build/sections/07-isolation.tex:64-73
- step: A mixed tied-free extension restricts along an intermediate base.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- General port of `infra_72_tiedFree_restrict_factor`. If `f : A → B` factors as
`A → A' → B` with levels `ν ≤ ν' ≤ μ`, a mixed tied-free extension over `B` read back
over `A'` is a mixed tied-free extension along `A → A'`. Not a paper statement: the
single-model lemma is an internal step, with `ν' = ν`. -/
theorem infra_72s_tiedFree_restrict_factor {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S}
    {ν ν' μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hν' : ν' ∈ W.eligible}
    {hμ : μ ∈ W.eligible} (hνν' : ν ≤ ν') (hν'μ : ν' ≤ μ)
    {A : W.Object ν hν} {A' : W.Object ν' hν'} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (_hf : W.permitted (X := A) (Y := B) f)
    (f₀ : SystemArrow K S (W.asSystem hν A) (W.asSystem hν' A'))
    (_hf₀ : W.permitted (X := A) (Y := A') f₀)
    (j : SystemArrow K S (W.asSystem hν' A') (W.asSystem hμ B))
    (hj : W.permitted (X := A') (Y := B) j)
    (hcomp : SystemArrow.comp f₀ j = f)
    (q : TupleOver K S W hν A) (qB : TupleOver K S W hμ B)
    (eB : q.idx ≃ qB.idx) (hidx : #q.idx < ν)
    (hT : General.IsTiedFreeMixed f q qB eB) :
    General.IsTiedFreeMixed f₀ q (qB.restrict j hj) eB := by
  intro seq ι Z Z0 hlong hιτ hιν hmv
  have hcard : #(q.idx ⊕ ι) < ν := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (W.eligible_infinite ν hν) hidx hιν
  have hmv' : General.infra78IsMoveMixed f seq (General.pushParams j Z) Z0 := by
    intro i
    let src := seqJoint
      (fun k => (⟨(seq.family i k).1, f₀.onVertex (seq.family i k).1 (seq.family i k).2⟩ :
        Occurrence K S (W.asSystem hν' A'))) Z
    have hp := W.diagram_preserved A' B j hj src
      (hcard.trans_le hνν') (hcard.trans_le (hνν'.trans hν'μ))
    have himg : (fun t => (⟨(src t).1, j.onVertex (src t).1 (src t).2⟩ :
        Occurrence K S (W.asSystem hμ B))) =
        seqJoint (fun k => (⟨(seq.family i k).1,
          f.onVertex (seq.family i k).1 (seq.family i k).2⟩ :
          Occurrence K S (W.asSystem hμ B))) (General.pushParams j Z) := by
      funext t
      cases t with
      | inl k =>
        change (⟨(seq.family i k).1, j.onVertex _ (f₀.onVertex _ (seq.family i k).2)⟩ :
          Occurrence K S (W.asSystem hμ B)) =
          ⟨(seq.family i k).1, f.onVertex _ (seq.family i k).2⟩
        exact Sigma.ext rfl (heq_of_eq (congrFun (congrArg (fun g => g.onVertex (seq.family i k).1)
          hcomp) (seq.family i k).2))
      | inr t => rfl
    rw [himg] at hp
    exact W.diagram_trans A A' B _ _ _ (hmv i) hp
  have T := hT seq (General.pushParams j Z) Z0 hlong hιτ hιν hmv'
  refine infra_613s_diagramEq_of_eq T (fun _ => rfl) ?_
  intro t
  cases t with
  | inl i => rfl
  | inr t =>
    change (⟨(Z t).1, (SystemArrow.comp j qB.incl).onVertex (Z t).1 (Z t).2⟩ :
      Occurrence K S (W.asSystem qB.hν qB.host)) =
      ⟨(Z t).1, qB.incl.onVertex (Z t).1 (j.onVertex (Z t).1 (Z t).2)⟩
    rfl

end
end AEC
