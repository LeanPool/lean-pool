/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sEbEngine

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the seed stage X_0 ≤ Y_0 with bookkeeping sets R_0 = I_p (moved to X_0) and S_0 = R_0 ∪ b
- excerpt: aec.tex 2944-2956 "Extend X by a presentation arrow to a level-κ object X_0, and choose
  Y_0 ≥ X_0 containing a realization b of the free lift of p. ... we also keep increasing
  continuous sets R_i ⊆ X_i, S_i ⊆ Y_i, R_i ⊆ S_i, |R_i|, |S_i| ≤ ρ, with I_p ⊆ R_i and b ⊆ S_i."
- note: piece of `infra_78s_eb_matrix`; counterpart of the single-model seed stage of
  `infra78PairMatrix`. Proved (Dec 8): R_0 = the image of the coordinates of the approximation
  list (`|κIndex × p.idx| < λ < ρ`), S_0 = j_0[R_0] ∪ b. Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **The seed stage.** -/
theorem infra_78s_eb_seed {W : WorkingScheme K S} {μ κ ρ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible} {X : W.Object μ hμ} {p : TupleOver K S W hμ X}
    (hμρ : μ < ρ) (hpρ : #p.idx ≤ ρ) (seq : ApproximationSequence p) (X0 Y0 : W.Object κ hκ)
    (ι0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hκ X0))
    (hι0 : W.permitted (X := X) (Y := X0) ι0)
    (j0 : SystemArrow K S (W.asSystem hκ X0) (W.asSystem hκ Y0))
    (hj0 : W.permitted (X := X0) (Y := Y0) j0)
    (b0 : p.idx → Occurrence K S (W.asSystem hκ Y0))
    (hg : SameGaloisType p ((asTuple j0 hj0 b0).restrict ι0 hι0) (Equiv.refl _) (Equiv.refl _))
    (hf : General.IsTiedFreeMixed ι0 p (asTuple j0 hj0 b0) (Equiv.refl _)) :
    Nonempty (General.Stage78 W hμ hκ X p seq ρ) := by
  have hρ : ℵ₀ ≤ ρ := (W.eligible_infinite μ hμ).trans hμρ.le
  let R0 : Set (Occurrence K S (W.asSystem hκ X0)) :=
    Set.range (fun x : seq.κIndex × p.idx => ι0.mapOcc (seq.family x.1 x.2))
  have hR0 : #R0 ≤ ρ := Cardinal.mk_range_le.trans (seq.concat_bounded.le.trans hμρ.le)
  exact ⟨{ Xo := X0, Yo := Y0, j := j0, j_arrow := hj0, ι := ι0, ι_arrow := hι0, b := b0
           R := R0, Sb := j0.mapOcc '' R0 ∪ Set.range b0
           R_card := hR0
           S_card := (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hρ
             (Cardinal.mk_image_le.trans hR0) (Cardinal.mk_range_le.trans hpρ))
           R_sub_S := Set.subset_union_left
           anchors := fun a k => ⟨(a, k), rfl⟩
           b_mem := fun a => Or.inr ⟨a, rfl⟩
           mark_type := hg
           inv5 := hf }⟩

end
end AEC
