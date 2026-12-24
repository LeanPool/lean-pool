/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.ResultsSupport

/-!
# Theorem 9.6 in dimension zero

The base of the paper's joint induction (aec.tex, "Proof of Lemma 9.5 and Theorem 9.6"): "For
`n = 0` the diagram assertion is empty, and joint embedding gives completion." For the iterated
construction, `C_0` reindexes the single-model scheme (`CubeScheme.AtZero`), whose objects at one
level are isomorphic by categoricity and whose arrows are all strong maps; `AtZero.full` lifts
the isomorphism to a permitted arrow of `C_0`. A `0`-cube has no proper faces, so the boundary
condition is vacuous.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- A `0`-cube has no proper faces. -/
theorem IsProper.fin_zero_false {s : Set (Fin 0)} (hs : IsProper s) : False :=
  hs (Set.eq_univ_of_forall fun i => i.elim0)

/-- **Theorem 9.6 for `n = 0`**, at every eligible level of a marked zero cube (no threshold,
and no mark hypothesis is needed since a `0`-cube has no boundary). Two objects at one level
have the same empty diagram, so they are isomorphic in the scheme. -/
theorem infra_9_6_zero (K : AbstractElementaryClass.{u}) (C : CubeScheme K 0) (hC : C.IsMarked) :
    ∀ μ (hμ : μ ∈ C.W.eligible) (J Kf : C.W.Object μ hμ)
      (h : BoundaryMap K (C.faces _ J) (C.faces _ Kf)),
      ∃ (Star : C.W.Object μ hμ)
        (toJ : SystemArrow K (cubeShape.{u} 0) (C.W.asSystem _ J) (C.W.asSystem _ Star))
        (toK : SystemArrow K (cubeShape.{u} 0) (C.W.asSystem _ Kf) (C.W.asSystem _ Star)),
        C.W.permitted (X := J) (Y := Star) toJ ∧ C.W.permitted (X := Kf) (Y := Star) toK ∧
        ∀ (s : Set (Fin 0)) (hs : IsProper s) (x : ((C.faces _ J).obj s).carrier),
          toJ.onVertex ⟨s⟩ x = toK.onVertex ⟨s⟩ (h.onFace hs x) := by
  intro μ hμ J Kf h
  have hμpos : 0 < μ := aleph0_pos.trans_le (hC.working μ hμ).infinite
  let xs : PEmpty.{u + 1} → Occurrence K (cubeShape.{u} 0) (C.W.asSystem hμ J) :=
    fun i => PEmpty.elim i
  let ys : PEmpty.{u + 1} → Occurrence K (cubeShape.{u} 0) (C.W.asSystem hμ Kf) :=
    fun i => PEmpty.elim i
  have hα : #(PEmpty.{u + 1}) < μ := by simpa using hμpos
  obtain ⟨e, he, _⟩ := (C.W.diagram_iso J Kf xs ys hα).mp (C.W.diagram_empty J Kf)
  exact ⟨Kf, e, SystemArrow.refl _, C.W.structural_iso J Kf e he,
    C.W.structural_iso Kf Kf _ (C.W.isStructIso_refl Kf),
    fun s hs _ => (IsProper.fin_zero_false hs).elim⟩

end
end AEC
