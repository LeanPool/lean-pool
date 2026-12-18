/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedType
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedCongr

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: tied freeness of a marked list does not depend on the indexing of the list
- excerpt: aec.tex 2981 "There are at most ρ^λ = ρ possible lists in the resulting fixed S_j. ...
  Consequently one fixed list d witnesses nonfree extensions at stationarily many stages."
- note: piece of `infra_78s_stage`: the fixed list is counted up to reindexing by its length (a
  cardinal ≤ λ); freeness is invariant under that reindexing. Proved (Dec 8): left congruence
  (`infra_79s_tiedFreeMixed_left_congr`, equal joints) and right congruence along the identity
  Galois identification (`infra_79s_tiedFreeMixed_right_congr`). Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Reindexing a list keeps tied freeness (any scheme).** -/
theorem infra_78s_tied_reindex {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A B Y : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (j : SystemArrow K S (W.asSystem hμ B) (W.asSystem hμ Y))
    (hj : W.permitted (X := B) (Y := Y) j) {I I' : Type u}
    (V : I → Occurrence K S (W.asSystem hμ Y)) (V' : I' → Occurrence K S (W.asSystem hμ Y))
    (π : I' ≃ I) (hV : ∀ t, V' t = V (π t)) (hI : #I < μ)
    (h : General.IsTiedFree f ((asTuple j hj V).restrict f hf) (asTuple j hj V) (Equiv.refl _)) :
    General.IsTiedFree f ((asTuple j hj V').restrict f hf) (asTuple j hj V') (Equiv.refl _) := by
  classical
  have hI' : #I' < μ := (Cardinal.mk_congr π).trans_lt hI
  have hL : General.IsTiedFreeMixed f ((asTuple j hj V').restrict f hf) (asTuple j hj V)
      (π.trans (Equiv.refl _)) := by
    have h' : General.IsTiedFreeMixed f ((asTuple j hj V).restrict f hf) (asTuple j hj V)
        (Equiv.refl _) := h
    refine infra_79s_tiedFreeMixed_left_congr (q := (asTuple j hj V).restrict f hf)
      (q' := (asTuple j hj V').restrict f hf) (qB := asTuple j hj V) f (Equiv.refl _) π h'
      (fun {β} Z hβ => ?_)
    have heq : (typeJoint (p := (asTuple j hj V').restrict f hf) Z) =
        (fun s => typeJoint (p := (asTuple j hj V).restrict f hf) Z (Sum.map π id s)) := by
      funext s
      rcases s with t | b
      · exact hV t
      · rfl
    rw [heq]
    exact W.diagram_refl _ _
  have hS : SameGaloisType (asTuple j hj V) (asTuple j hj V') π.symm (Equiv.refl _) := by
    refine ⟨μ, hμ, Y, SystemArrow.refl _, SystemArrow.refl _,
      W.structural_iso Y Y _ (W.isStructIso_refl Y), W.structural_iso Y Y _ (W.isStructIso_refl Y),
      fun v => rfl, fun t => ?_⟩
    change (⟨(V (π.symm.symm t)).1, (V (π.symm.symm t)).2⟩ : Occurrence K S (W.asSystem hμ Y)) =
      ⟨(V' t).1, (V' t).2⟩
    rw [Equiv.symm_symm, hV t]
  have hR := infra_79s_tiedFreeMixed_right_congr (q := (asTuple j hj V').restrict f hf)
    (qB := asTuple j hj V) (qB' := asTuple j hj V') f (π.trans (Equiv.refl _)) π.symm hL hS hI'
    (le_refl μ) (le_refl μ)
  have key : ∀ e' : I' ≃ I', e' = Equiv.refl _ →
      General.IsTiedFreeMixed f ((asTuple j hj V').restrict f hf) (asTuple j hj V') e' →
      General.IsTiedFree f ((asTuple j hj V').restrict f hf) (asTuple j hj V') (Equiv.refl _) := by
    rintro e' rfl h'
    exact h'
  exact key _ (by ext t; exact π.symm_apply_apply t) hR

end
end AEC
