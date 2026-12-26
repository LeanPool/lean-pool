/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.IncrementGlue
public import LeanPool.AbstractElementaryCategoricity.Section9.ResultsSupport

/-!
# From a marked-pair arrow to boundary diagrams of the successor cube

Lemma 9.5, successor step (AEC/Section9/text.md:157): "Lemma 8.2 now extends it to an
isomorphism of the marked pairs matching (a, v) with (e(a), h(v)). Every bounded boundary list is
of this form. Thus its full `C_n`-diagram is preserved, including cross-face equalities."

A `MarkedArrow` of the axis pairs that matches the marks by position glues to a permitted arrow
of the successor cube (`Increment.glue_permitted`). If it agrees with the induced lower arrow on
the lower-layer entries of a boundary list and with the induced upper boundary map on its
upper-layer entries, it carries the whole list to its image under the boundary map, so the joint
diagram (including equalities on overlaps) is preserved.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ}

namespace CubeScheme

/-- Every stage of the iteration carries a prescription commuting with isomorphisms. -/
theorem IteratedIncrement.commutesWithIso {W : WorkingScheme K oneVertexShape}
    {r : StationaryPrescription K _ W} {C : CubeScheme K n} {p : StationaryPrescription K _ C.W}
    (it : IteratedIncrement W r n C p) : p.CommutesWithIso := by
  cases it with
  | zero _ _ iso _ => exact iso
  | succ _ _ _ _ iso _ => exact iso

variable {C : CubeScheme K n} {D : CubeScheme K (n + 1)}

namespace Increment

variable {p : StationaryPrescription K _ C.W} (step : Increment C D p)
variable {μ : Cardinal.{u}} {hμ : μ ∈ D.W.eligible}

/-- Every occurrence of the successor cube is pulled back from exactly one layer. -/
theorem pullOcc_cases (A : D.W.Object μ hμ)
    (o : Occurrence K (cubeShape.{u} (n + 1)) (D.W.asSystem hμ A)) :
    (∃ o', step.lower.pullOcc A o' = o) ∨ ∃ o', step.upper.pullOcc A o' = o := by
  obtain ⟨w, x⟩ := o
  obtain ⟨b, s, hs⟩ := step.exists_layer_vmap w
  cases b
  · simp only [layer_false] at hs
    subst hs
    exact Or.inl ⟨⟨s, step.lower.iso A s x⟩, by
      change (⟨step.lower.vmap s, (step.lower.iso A s).symm (step.lower.iso A s x)⟩ :
        Occurrence K (cubeShape.{u} (n + 1)) (D.W.asSystem hμ A)) = ⟨step.lower.vmap s, x⟩
      rw [Language.Equiv.symm_apply_apply]⟩
  · simp only [layer_true] at hs
    subst hs
    exact Or.inr ⟨⟨s, step.upper.iso A s x⟩, by
      change (⟨step.upper.vmap s, (step.upper.iso A s).symm (step.upper.iso A s x)⟩ :
        Occurrence K (cubeShape.{u} (n + 1)) (D.W.asSystem hμ A)) = ⟨step.upper.vmap s, x⟩
      rw [Language.Equiv.symm_apply_apply]⟩

/-- Over the vertical inclusions, the induced upper boundary map agrees with the induced lower
arrow: "a boundary map h: ∂Y⁻ → ∂Y⁺ agreeing with e on ∂X⁻" (text.md:101). -/
theorem upperBoundaryMap_axis_incl {J Kf : D.W.Object μ hμ}
    (h : BoundaryMap K (D.faces hμ J) (D.faces hμ Kf)) (s : Set (Fin n)) (hs : IsProper s)
    (x : ((C.faces (step.lower.levels hμ) (step.lower.obj J)).obj s).carrier) :
    (Layer.upperBoundaryMap (L := step.upper) J Kf h).onFace hs
        ((step.axis J).incl.onVertex ⟨s⟩ x) =
      (step.axis Kf).incl.onVertex ⟨s⟩
        ((Layer.lowerSystemArrow (L := step.lower) J Kf h).onVertex ⟨s⟩ x) := by
  have hd : (step.lower.vmap ⟨s⟩).down ⊆ (step.upper.vmap ⟨s⟩).down := by
    rw [step.lower.face, step.upper.face]; exact Set.subset_insert ..
  have hL : IsProper (step.lower.vmap ⟨s⟩).down := step.lower.lower_vmap_proper ⟨s⟩
  have hU : IsProper (step.upper.vmap ⟨s⟩).down := by
    rw [step.upper.face]; exact (layerFace_upper_proper_iff _).2 hs
  let x₀ := (step.lower.iso J ⟨s⟩).symm x
  have hA : (step.upper.iso J ⟨s⟩).symm ((step.axis J).incl.onVertex ⟨s⟩ x) =
      (D.faces hμ J).incl hd x₀ := by
    have hv := (step.axis J).vertical s x₀
    have hx : step.lower.iso J ⟨s⟩ x₀ = x := Language.Equiv.apply_symm_apply _ _
    have hv' := hv.trans (congrArg ((step.axis J).incl.onVertex ⟨s⟩) hx)
    exact (congrArg (step.upper.iso J ⟨s⟩).symm hv').symm.trans
      (Language.Equiv.symm_apply_apply _ _)
  have hc : h.onFace hU ((D.faces hμ J).incl hd x₀) =
      (D.faces hμ Kf).incl hd (h.onFace hL x₀) :=
    DFunLike.congr_fun (h.compat hL hU hd) x₀
  have hB := (step.axis Kf).vertical s (h.onFace hL x₀)
  change step.upper.iso Kf ⟨s⟩
      (h.onFace hU ((step.upper.iso J ⟨s⟩).symm ((step.axis J).incl.onVertex ⟨s⟩ x))) =
    (step.axis Kf).incl.onVertex ⟨s⟩ (step.lower.iso Kf ⟨s⟩ (h.onFace hL x₀))
  exact (congrArg (fun y => step.upper.iso Kf ⟨s⟩ (h.onFace hU y)) hA).trans
    ((congrArg (step.upper.iso Kf ⟨s⟩) hc).trans hB)

/-- Occurrence form: a boundary entry of the upper layer lying in the lower layer is moved by
the induced upper boundary map exactly as the lower arrow moves it. -/
theorem upperBoundaryMap_axis_mapOcc {J Kf : D.W.Object μ hμ}
    (h : BoundaryMap K (D.faces hμ J) (D.faces hμ Kf))
    (o : Occurrence K (cubeShape.{u} n) (C.W.asSystem (step.upper.levels hμ) (step.upper.obj J)))
    (hs : IsProper o.1.down)
    (x : Occurrence K (cubeShape.{u} n) (C.W.asSystem (step.lower.levels hμ) (step.lower.obj J)))
    (hx : o = (step.axis J).incl.mapOcc x) :
    (⟨o.1, (Layer.upperBoundaryMap (L := step.upper) J Kf h).onFace hs o.2⟩ :
        Occurrence K (cubeShape.{u} n)
          (C.W.asSystem (step.upper.levels hμ) (step.upper.obj Kf))) =
      (step.axis Kf).incl.mapOcc ((Layer.lowerSystemArrow (L := step.lower) J Kf h).mapOcc x) := by
  subst hx
  obtain ⟨⟨s⟩, y⟩ := x
  exact congrArg (Sigma.mk _) (step.upperBoundaryMap_axis_incl h s hs y)

/-- No occurrence is pulled back from both layers. -/
theorem lower_pullOcc_ne_upper (A : D.W.Object μ hμ)
    (o₁ : Occurrence K (cubeShape.{u} n) (C.W.asSystem (step.lower.levels hμ) (step.lower.obj A)))
    (o₂ : Occurrence K (cubeShape.{u} n) (C.W.asSystem (step.upper.levels hμ) (step.upper.obj A))) :
    step.lower.pullOcc A o₁ ≠ step.upper.pullOcc A o₂ := by
  intro heq
  have hv : (step.layer false).vmap o₁.1 = (step.layer true).vmap o₂.1 :=
    congrArg Sigma.fst heq
  exact Bool.false_ne_true (step.layer_vmap_inj hv).1

/-- The vertical commutation of a marked arrow of the axis pairs. -/
theorem verticalComm_of_markedArrow {ν : Cardinal.{u}} {hν : ν ∈ D.W.eligible}
    {A : D.W.Object μ hμ} {B : D.W.Object ν hν}
    (a : MarkedArrow K _ C.W p (step.axis A).pair (step.axis B).pair) :
    step.VerticalComm (A := A) (B := B)
      (fun b => match b with | false => a.onX | true => a.onY) := by
  intro s y
  exact DFunLike.congr_fun (congrArg (fun f => f.onVertex s) a.comm) y

/-- **Lemma 9.5, successor step: the boundary diagram from a marked-pair arrow.** A marked arrow
of the axis pairs, matching the marks by position, that agrees with the induced lower arrow on
the lower-layer entries of a bounded boundary list and with the induced upper boundary map on its
upper-layer entries preserves the joint `D`-diagram of the list and its image. -/
theorem boundary_diagram_of_markedArrow {J Kf : D.W.Object μ hμ}
    (h : BoundaryMap K (D.faces hμ J) (D.faces hμ Kf))
    {α : Type u} (xs : α → BoundaryElt (D.faces hμ J)) (hα : #α < μ)
    (a : MarkedArrow K _ C.W p (step.axis J).pair (step.axis Kf).pair)
    (ha : a.markMap = (p.arity _ (step.lower.obj J)).trans (p.arity _ (step.lower.obj Kf)).symm)
    (hlow : ∀ i o, step.lower.pullOcc J o = D.boundaryOcc J (xs i).1.val (xs i).2 →
      a.onX.mapOcc o = (Layer.lowerSystemArrow (L := step.lower) J Kf h).mapOcc o)
    (hup : ∀ i o, step.upper.pullOcc J o = D.boundaryOcc J (xs i).1.val (xs i).2 →
      ∀ hs : IsProper o.1.down,
        a.onY.mapOcc o = ⟨o.1, (Layer.upperBoundaryMap (L := step.upper) J Kf h).onFace hs o.2⟩) :
    D.W.DiagramEq (X := J) (Y := Kf)
      (fun i => D.boundaryOcc J (xs i).1.val (xs i).2)
      (fun i => D.boundaryOcc Kf (xs i).1.val (h.onFace (xs i).1.property (xs i).2)) := by
  let g : step.LayerArrows J Kf := fun b => match b with | false => a.onX | true => a.onY
  have hv : step.VerticalComm g := step.verticalComm_of_markedArrow a
  let F := step.glue g hv
  have hF : D.W.permitted (X := J) (Y := Kf) F := step.glue_permitted a ha hv
  have hd := D.W.diagram_preserved J Kf F hF
    (fun i => D.boundaryOcc J (xs i).1.val (xs i).2) hα hα
  refine (congrArg (D.W.DiagramEq (X := J) (Y := Kf)
    (fun i => D.boundaryOcc J (xs i).1.val (xs i).2)) (funext fun i => ?_)).mp hd
  change F.mapOcc (D.boundaryOcc J (xs i).1.val (xs i).2) = _
  rcases step.pullOcc_cases J (D.boundaryOcc J (xs i).1.val (xs i).2) with ⟨o, ho⟩ | ⟨o, ho⟩
  · have hg : ∀ v x, a.onX.onVertex v (step.lower.iso J v x) =
        step.lower.iso Kf v (F.onVertex (step.lower.vmap v) x) :=
      fun v x => (step.glue_lower g hv v x).symm
    rw [← ho, step.lower.mapOcc_pullOcc F a.onX hg]
    exact (congrArg (step.lower.pullOcc Kf) (hlow i o ho)).trans
      (step.lower.boundaryOcc_pullOcc h o (step.lower.lower_vmap_proper _) _ ho.symm
        (xs i).1.property).symm
  · have hg : ∀ v x, a.onY.onVertex v (step.upper.iso J v x) =
        step.upper.iso Kf v (F.onVertex (step.upper.vmap v) x) :=
      fun v x => (step.glue_upper g hv v x).symm
    have hw : (step.upper.vmap ⟨o.1.down⟩).down = (xs i).1.val :=
      congrArg (fun w : Occurrence K (cubeShape.{u} (n + 1)) (D.W.asSystem hμ J) => w.1.down) ho
    have hp' : IsProper (step.upper.vmap ⟨o.1.down⟩).down := hw ▸ (xs i).1.property
    have hs : IsProper o.1.down := by
      rw [step.upper.face] at hp'
      exact (layerFace_upper_proper_iff _).1 hp'
    rw [← ho, step.upper.mapOcc_pullOcc F a.onY hg]
    exact (congrArg (step.upper.pullOcc Kf) (hup i o ho hs)).trans
      (step.upper.boundaryOcc_pullOcc h o hp' _ ho.symm (xs i).1.property).symm

end Increment

end CubeScheme

end
end AEC
