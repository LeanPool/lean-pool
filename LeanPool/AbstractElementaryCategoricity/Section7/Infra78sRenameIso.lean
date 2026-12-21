/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sRename

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: renaming U along the isomorphism X ≃ A keeps relative isolation
- excerpt: aec.tex 3001 "Renaming U along this isomorphism gives the asserted extension of the
  original X."
- note: piece of `general_proposition_7_8_scheme`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Relative isolation over `A` passes to `X` along a structural isomorphism `X ≃ A`. -/
theorem infra_78s_rename_iso {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (_hW : IsWorkingPackage W) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X A U : W.Object μ hμ}
    (φ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
    (hφ : W.IsStructIso (X := X) (Y := A) φ)
    (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ U))
    (hincl : W.permitted (X := A) (Y := U) incl)
    {uIdx cIdx : Type u} (v : uIdx ⊕ cIdx → Occurrence K S (W.asSystem hμ U))
    (h : IsRelativelyIsolated (asTuple incl hincl v) (Equiv.refl _)) :
    IsRelativelyIsolated
      (asTuple (SystemArrow.comp φ incl) (W.comp φ incl (W.structural_iso X A φ hφ) hincl) v)
      (Equiv.refl _) := by
  classical
  have hb := W.isStructIso_bijective X A φ hφ
  have hφp : W.permitted (X := X) (Y := A) φ := W.structural_iso X A φ hφ
  let ψ := infra79sInvArrow φ hb
  have hψ : W.permitted (X := A) (Y := X) ψ := by
    refine W.coherent ψ (SystemArrow.refl _) φ
      (W.structural_iso A A _ (W.isStructIso_refl A)) hφp (fun w => ?_)
    ext y
    exact infra_79s_invArrow_right φ hb w y
  obtain ⟨ι, Z, hι, hZ⟩ := h
  let baseA := asTuple incl hincl v
  let Z' : ι → Occurrence K S (W.asSystem hμ X) := fun j => ψ.mapOcc (Z j)
  refine ⟨ι, Z', hι, ?_⟩
  intro q' e' hq'ν hmarg hdiag
  have hmarg' := infra_79s_sameGalois_unrestrict φ hφp ψ hψ (infra_79s_invArrow_right φ hb)
    (t1 := baseA.marginal (Equiv.refl _)) (t2 := q'.marginal e') hmarg
  have hdiag' : W.DiagramEq (X := baseA.host) (Y := (q'.restrict ψ hψ).host)
      (alignJoint (Equiv.refl _) (typeJoint (p := baseA) Z))
      (alignJoint e' (typeJoint (p := q'.restrict ψ hψ) Z)) := by
    have hz : typeJoint (p := baseA.restrict φ hφp) Z' = typeJoint (p := baseA) Z := by
      funext j
      rcases j with k | j
      · rfl
      · change (⟨(Z j).1, incl.onVertex (Z j).1 (φ.onVertex (Z j).1
          (ψ.onVertex (Z j).1 (Z j).2))⟩ : Occurrence K S (W.asSystem hμ U)) = _
        rw [infra_79s_invArrow_right φ hb]
        rfl
    have hz' : typeJoint (p := q'.restrict ψ hψ) Z = typeJoint (p := q') Z' := by
      funext j
      rcases j with k | j <;> rfl
    rw [hz', ← hz]
    exact hdiag
  have hA := hZ (q'.restrict ψ hψ) e' hq'ν hmarg' hdiag'
  exact infra_79s_sameGalois_restrict_cancel φ hφp ψ hψ (infra_79s_invArrow_left φ hb) hA

end
end AEC
