/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.MarkLayout
public import LeanPool.AbstractElementaryCategoricity.Section9.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section9.ProjectionBranches

/-! # Boundary type one -/

@[expose] public section

namespace AEC.CubeScheme

universe u

open FirstOrder Cardinal

/-- In a one-axis cube, the entire boundary is retained by the lower projection. Type
reflection for that projection therefore identifies boundary tuples over the full base. -/
theorem boundary_type_one {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {C : CubeScheme K 0} {D : CubeScheme K 1}
    {p : StationaryPrescription K _ C.W} (step : Increment C D p)
    (hC : C.IsMarked) (hD : D.IsMarked) :
    ∃ T, EligibleSubclass D.W.eligible T ∧
      ∀ μ (hμ : μ ∈ D.W.eligible), μ ∈ T → ∀ (X Y Z : D.W.Object μ hμ)
        (a : SystemArrow K _ (D.W.asSystem hμ X) (D.W.asSystem hμ Y))
        (b : SystemArrow K _ (D.W.asSystem hμ X) (D.W.asSystem hμ Z))
        (ha : D.W.permitted (X := X) (Y := Y) a)
        (hb : D.W.permitted (X := X) (Y := Z) b)
        (h : BoundaryMap K (D.faces hμ Y) (D.faces hμ Z)), h.PreservesMarks D →
        (∀ s (hs : IsProper s) x, h.onFace hs (a.onVertex ⟨s⟩ x) = b.onVertex ⟨s⟩ x) →
        ∀ {ι : Type u} (t : ι → Occurrence K _ (D.W.asSystem hμ Y))
          (ht : ∀ i, IsProper (t i).1.down), #ι < μ →
          SameGaloisType (asTuple a ha t)
            (asTuple b hb (fun i => D.boundaryOcc Z _ (h.onFace (ht i) (t i).2)))
            (Equiv.refl _) (Equiv.refl _) := by
  classical
  let P := step.lower.toSchemeProjection
  obtain ⟨T, hT, H⟩ := P.reflects_sameLevel hD.package hC.package step.lower_comparison
    D.W.eligible hD.eligible
  refine ⟨T, hT, ?_⟩
  intro μ hμ hμT X Y Z a b ha hb h hm hc ι t ht hι
  have hv (s : Set (Fin 1)) (hs : IsProper s) :
      P.vmap (⟨∅⟩ : (cubeShape.{u} 0).Vertex) = ⟨s⟩ := by
    apply ULift.ext
    change (step.lower.vmap ⟨∅⟩).down = s
    rw [step.lower.face, IsProper.fin_one_eq_empty hs]
    simp [layerFace]
  have hex (i : ι) : ∃ w : Σ v : (cubeShape.{u} 0).Vertex,
      ((D.W.asSystem hμ Y).obj (P.vmap v)).carrier,
      (⟨P.vmap w.1, w.2⟩ : Occurrence K _ (D.W.asSystem hμ Y)) = t i := by
    have transport {v w : (cubeShape.{u} 1).Vertex} (he : v = w)
        (x : ((D.W.asSystem hμ Y).obj w).carrier) :
        ∃ y, (⟨v, y⟩ : Occurrence K _ (D.W.asSystem hμ Y)) = ⟨w, x⟩ := by
      subst w
      exact ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := transport (hv (t i).1.down (ht i)) (t i).2
    exact ⟨⟨⟨∅⟩, y⟩, hy⟩
  choose ts hts using hex
  let us : P.Retained Z ι := fun i =>
    ⟨(ts i).1, h.onFace (step.lower.lower_vmap_proper (ts i).1) (ts i).2⟩
  let r : P.RetainedOver hμ X := ⟨μ, hμ, Y, a, ha, ι, ts⟩
  let s : P.RetainedOver hμ X := ⟨μ, hμ, Z, b, hb, ι, us⟩
  let g := Layer.lowerSystemArrow (L := step.lower) Y Z h
  have hg : C.W.permitted (X := P.obj Y) (Y := P.obj Z) g :=
    step.lower_permitted hC h hm
  have hp : SameGaloisType r.toProj s.toProj (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨μ, P.levels hμ, P.obj Z, g, SystemArrow.refl _, hg,
      C.W.structural_iso _ _ _ (C.W.isStructIso_refl _), ?_, ?_⟩
    · intro v
      ext x
      change g.onVertex v ((P.arr X Y a ha).onVertex v x) =
        (P.arr X Z b hb).onVertex v x
      rw [P.arr_apply, P.arr_apply]
      change P.iso Z v (h.onFace _ ((P.iso Y v).symm
        (P.iso Y v (a.onVertex (P.vmap v) ((P.iso X v).symm x))))) = _
      rw [Language.Equiv.symm_apply_apply]
      exact congrArg (P.iso Z v) (hc _ (step.lower.lower_vmap_proper v) _)
    · intro i
      change g.mapOcc (P.proj ts i) = P.proj us i
      apply Sigma.ext
      · rfl
      · apply heq_of_eq
        change P.iso Z (ts i).1 (h.onFace _ ((P.iso Y (ts i).1).symm
          (P.iso Y (ts i).1 (ts i).2))) = _
        rw [Language.Equiv.symm_apply_apply]
        rfl
  have hr := H μ hμT hμ X r s (Equiv.refl _) rfl rfl hι hp
  have hts' : P.full ts = t := funext hts
  have hus : P.full us = fun i => D.boundaryOcc Z _ (h.onFace (ht i) (t i).2) := by
    funext i
    have move : ∀ (o : Occurrence K _ (D.W.asSystem hμ Y)) (ho : IsProper o.1.down),
        (⟨P.vmap (ts i).1, (ts i).2⟩ : Occurrence K _ (D.W.asSystem hμ Y)) = o →
        P.full us i = D.boundaryOcc Z _ (h.onFace ho o.2) := by
      rintro o ho rfl
      rfl
    exact move _ (ht i) (hts i)
  change SameGaloisType (asTuple a ha (P.full ts)) (asTuple b hb (P.full us))
    (Equiv.refl _) (Equiv.refl _) at hr
  unfold SameGaloisType at hr ⊢
  dsimp only [asTuple] at hr ⊢
  rw [hts', hus] at hr
  exact hr

end AEC.CubeScheme
