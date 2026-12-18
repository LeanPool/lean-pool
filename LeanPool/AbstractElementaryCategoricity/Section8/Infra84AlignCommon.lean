/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma84Layout
public import LeanPool.AbstractElementaryCategoricity.Section7.RelativeIsolation

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:428-446
- step: One equivalence aligns both joint lists with the layout list.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The shared reindex from the concatenated joint index to the empty-parameter joint index
used by `infra_79s_diagramEq_of_sameGalois`. -/
def infra84AlignE (ι bIdx β : Type u) :
    (ι ⊕ bIdx) ⊕ β ≃ ((ι ⊕ bIdx) ⊕ β) ⊕ PEmpty.{u + 1} :=
  (Equiv.sumEmpty ((ι ⊕ bIdx) ⊕ β) PEmpty.{u + 1}).symm

/-- Both joint lists, composed with one equivalence `e`, equal the layout list composed with
that same `e`. The equivalence is built at the index `(ι ⊕ bIdx) ⊕ β`, not at either tuple's
`.idx` field. -/
theorem infra_84_align_common {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F)
    {ι β : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (z : β → Occurrence K S (W.asSystem B.base.hμ B.AH)) :
    let e := infra84AlignE ι F.M.bIdx β
    let Z : PEmpty.{u + 1} → Occurrence K S (W.asSystem B.base.hμ B.AH) := fun p => p.elim
    (alignJoint (Equiv.refl ((ι ⊕ F.M.bIdx) ⊕ β))
        (typeJoint (p := B.jointT u z) Z)) ∘ e = (B.jointT u z).val ∧
    (alignJoint (Equiv.refl ((ι ⊕ F.M.bIdx) ⊕ β))
        (typeJoint (p := B.jointUH u z) Z)) ∘ e = (B.jointUH u z).val ∧
    (alignJoint (Equiv.refl ((ι ⊕ F.M.bIdx) ⊕ β))
        (typeJoint (p := B.jointT' u z) Z)) ∘ e = (B.jointT' u z).val := by
  intro e Z
  refine ⟨?_, ?_, ?_⟩
  · funext k
    rcases k with ((i | j) | z)
    all_goals
      unfold e
      simp [infra84AlignE, alignJoint, typeJoint, Equiv.sumEmpty_symm_apply, Equiv.refl_symm]
  · funext k
    rcases k with ((i | j) | z)
    all_goals
      unfold e
      simp [infra84AlignE, alignJoint, typeJoint, Equiv.sumEmpty_symm_apply, Equiv.refl_symm]
  · funext k
    rcases k with ((i | j) | z)
    all_goals
      unfold e
      simp [infra84AlignE, alignJoint, typeJoint, Equiv.sumEmpty_symm_apply, Equiv.refl_symm]

end
end AEC
