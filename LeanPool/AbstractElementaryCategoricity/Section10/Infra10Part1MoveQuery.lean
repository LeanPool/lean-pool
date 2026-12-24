/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part1Move
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralVocabulary

/-!
- result: Lemma 10.1 (Preservation of nonalgebraicity)
- source: source/openai-tex/build/sections/10-geometry.tex:21-23
- step: "the free-extension construction moves c into A, over enough of the chosen
  approximations for p"
- One move of a bounded query over the whole concatenated approximation sequence is a
  sequence-move (`General.infra78IsMoveMixed`); single-model form `infra_78_move_query_mixed`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Every query from `B` bounded below the level of `A` has a sequence-move into `A`. -/
theorem infra_10_1_move_query {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hsat : IsSaturated W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) (hνμ : ν ≤ μ)
    {p : TupleOver K S W hν A} (seq : ApproximationSequence p) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ B)) (hιν : #ι < ν) :
    ∃ Z0 : ι → Occurrence K S (W.asSystem hν A),
      General.infra78IsMoveMixed f seq Z Z0 := by
  classical
  let xs : seq.κIndex × p.idx → Occurrence K S (W.asSystem hν A) :=
    fun ij => seq.family ij.1 ij.2
  obtain ⟨Z0, hZ0⟩ := infra_10_1_move W hsat f hf hνμ xs Z seq.concat_bounded hιν
  refine ⟨Z0, fun i => ?_⟩
  let ρ : p.idx ⊕ ι → (seq.κIndex × p.idx) ⊕ ι := fun t =>
    match t with
    | Sum.inl j => Sum.inl (i, j)
    | Sum.inr k => Sum.inr k
  have hρ : Function.Injective ρ := by
    intro x y hxy
    cases x <;> cases y <;> simp_all [ρ]
  have hpre := WorkingScheme.diagramEq_precomp (W := W) A B _ _ ρ hρ hZ0
  convert hpre using 1 <;> funext t <;> cases t <;> rfl

end
end AEC
