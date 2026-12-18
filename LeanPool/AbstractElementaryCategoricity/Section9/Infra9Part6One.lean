/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section9.MarkLayout
public import LeanPool.AbstractElementaryCategoricity.Section9.IncrementGlue
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralProposition7Part5SchemeEmbed
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sM76Restrict

/-! # Infra9 part6 one -/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal


/-- In the first marked increment, a boundary map extends to the upper layer by
Proposition 7.5: the axis tuple is all-dominated and its type is transported by
the tied prescription. -/
theorem infra_9_6_one_upper
    {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {C : CubeScheme K 0} (p : StationaryPrescription K _ C.W)
    {D : CubeScheme K 1} (step : CubeScheme.Increment C D p)
    (working : C.IsMarked) (hTA : p.TiedAlongGeneral)
    (_hW : IsWorkingPackage C.W)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass C.W.eligible T5) :
    ∃ T, EligibleSubclass C.W.eligible T ∧
      ∀ μ, μ ∈ T → ∀ (hD : μ ∈ D.W.eligible)
        (J Kf : D.W.Object μ hD)
        (h : BoundaryMap K (D.faces hD J) (D.faces hD Kf))
        (_hm : h.PreservesMarks D),
        ∃ f : SystemArrow K (cubeShape.{u} 0)
            (C.W.asSystem (step.upper.levels hD) (step.upper.obj J))
            (C.W.asSystem (step.upper.levels hD) (step.upper.obj Kf)),
          C.W.permitted (X := step.upper.obj J) (Y := step.upper.obj Kf) f ∧
          SystemArrow.comp (step.axis J).incl f =
            SystemArrow.comp (CubeScheme.Layer.lowerSystemArrow (L := step.lower) J Kf h)
              (step.axis Kf).incl ∧
          ∀ i, f.mapOcc ((step.axis J).mark i) =
            (step.axis Kf).mark
              (((p.arity (step.lower.levels hD) (step.lower.obj J)).trans
                (p.arity (step.lower.levels hD) (step.lower.obj Kf)).symm) i) := by
  obtain ⟨T75, h75, H75⟩ :=
    general_proposition_7_5_scheme_embed C.W working.package T5 hT5
  obtain ⟨Tap, hAP, HAP⟩ :=
    infra_79s_amalgam_subclass C.W working.package T5 hT5
  let T := T75 ∩ Tap
  have h75W : EligibleSubclass C.W.eligible T75 := EligibleSubclass.trans h75 hT5
  have hAPW : EligibleSubclass C.W.eligible Tap := EligibleSubclass.trans hAP hT5
  have hT : EligibleSubclass C.W.eligible T := h75W.inter hAPW
  refine ⟨T, hT, ?_⟩
  intro μ hμT hD J Kf h hm
  let hμ0 := step.lower.levels hD
  let X := step.lower.obj J
  let X' := step.lower.obj Kf
  let Y := step.upper.obj J
  let Y' := step.upper.obj Kf
  let e := CubeScheme.Layer.lowerSystemArrow (L := step.lower) J Kf h
  have he : C.W.permitted (X := X) (Y := X') e :=
    step.lower_permitted working h hm
  let mJ := step.axis J
  let mK := step.axis Kf
  let pX := p.assign hμ0 X
  let pX' := p.assign hμ0 X'
  let σ := (p.arity hμ0 X).trans (p.arity hμ0 X').symm
  let g := SystemArrow.comp e mK.incl
  have hg : C.W.permitted (X := X) (Y := Y') g :=
    C.W.comp e mK.incl he mK.permitted
  let tK := (asTuple mK.incl mK.permitted mK.mark).restrict e he
  let tK' := tK.reindex σ
  have hTied : SameGaloisType pX (pX'.restrict e he) σ (Equiv.refl _) :=
    (hTA X X' e he).1
  have hTied' : SameGaloisType pX (pX'.restrict e he) (Equiv.refl _) σ.symm := by
    exact infra_79s_sameGalois_reindex hTied σ.symm (Equiv.refl _) σ.symm
      (by intro i; exact (σ.symm_apply_apply i).symm) (by intro i; rfl)
  have hK0 : SameGaloisType tK (pX'.restrict e he) (Equiv.refl _) (Equiv.refl _) :=
    infra_79s_sameGalois_restrict e he mK.realizes
  have hK0' : SameGaloisType (pX'.restrict e he) tK (σ.symm) (σ.symm) := by
    exact infra_79s_sameGalois_reindex hK0.symm σ.symm σ.symm σ.symm
      (by intro i; rfl) (by intro i; rfl)
  have hKreindex : SameGaloisType tK tK' σ.symm (Equiv.refl _) := by
    let id := SystemArrow.refl (C.W.asSystem hμ0 tK.host)
    have hid : C.W.permitted (X := tK.host) (Y := tK.host) id :=
      C.W.structural_iso _ _ id (C.W.isStructIso_refl _)
    refine ⟨μ, hμ0, tK.host, id, id, hid, hid, ?_, ?_⟩
    · intro v
      rfl
    · intro i
      change (⟨(tK.val (σ i)).1,
        id.onVertex (tK.val (σ i)).1 (tK.val (σ i)).2⟩ :
          Occurrence K _ (C.W.asSystem hμ0 tK.host)) =
        tK'.val i
      rfl
  have hK' : SameGaloisType (pX'.restrict e he) tK' σ.symm (Equiv.refl _) := by
    exact infra_79s_trans_at working.package (HAP μ hμT.2 (step.lower.levels hD))
      (show tK.ν = μ by rfl)
      (show (pX'.restrict e he).ν ≤ μ by
        change (p.assign hμ0 X').ν ≤ μ
        rw [p.assign_level])
      (show tK'.ν ≤ μ by rfl)
      hK0' hKreindex
  have hTarget : SameGaloisType pX tK' (Equiv.refl _) (Equiv.refl _) := by
    exact infra_79s_trans_at working.package (HAP μ hμT.2 (step.lower.levels hD))
      (show (pX'.restrict e he).ν = μ by
        change (p.assign hμ0 X').ν = μ
        exact p.assign_level hμ0 X')
      (show pX.ν ≤ μ by
        change (p.assign hμ0 X).ν ≤ μ
        rw [p.assign_level])
      (show tK'.ν ≤ μ by rfl)
      hTied' hK'
  have : Finite pX.idx := Finite.of_equiv _ (p.arity hμ0 X).symm
  have hidx : #pX.idx < μ :=
    (Cardinal.lt_aleph0_of_finite pX.idx).trans_le (C.W.eligible_infinite μ hμ0)
  have hSource : SameGaloisType pX
      (asTuple mJ.incl mJ.permitted mJ.mark) (Equiv.refl _) (Equiv.refl _) :=
    mJ.realizes.symm
  obtain ⟨f, hf, hcomm, hmark⟩ :=
    H75 μ hμT.1 hμ0 X Y pX mJ.incl mJ.permitted mJ.mark
      (p.assign_level hμ0 X) hidx mJ.dominated hSource
      μ hμ0 Y' g hg (mK.mark ∘ σ) le_rfl
      (by
        change SameGaloisType pX tK' (Equiv.refl _) (Equiv.refl _)
        simpa [tK', tK, TupleOver.restrict, TupleOver.reindex, pX, pX', g] using hTarget)
  refine ⟨f, hf, ?_, hmark⟩
  exact hcomm

/-- Complete a one-axis boundary map in the given target itself. The upper-layer extension
and the prescribed lower arrow form a marked-pair arrow, so the increment glue applies. -/
theorem infra_9_6_one
    {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {C : CubeScheme K 0} (p : StationaryPrescription K _ C.W)
    {D : CubeScheme K 1} (step : CubeScheme.Increment C D p)
    (working : C.IsMarked) (hTA : p.TiedAlongGeneral)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass C.W.eligible T5) :
    ∃ T, EligibleSubclass D.W.eligible T ∧
      ∀ μ, μ ∈ T → ∀ (hD : μ ∈ D.W.eligible)
        (J Kf : D.W.Object μ hD)
        (h : BoundaryMap K (D.faces hD J) (D.faces hD Kf)),
        h.PreservesMarks D →
        ∃ f : SystemArrow K (cubeShape.{u} 1) (D.W.asSystem hD J) (D.W.asSystem hD Kf),
          D.W.permitted (X := J) (Y := Kf) f ∧
          ∀ (s : Set (Fin 1)) (hs : IsProper s) (x : ((D.faces hD J).obj s).carrier),
            f.onVertex ⟨s⟩ x = h.onFace hs x := by
  obtain ⟨T, hT, H⟩ :=
    infra_9_6_one_upper p step working hTA working.package T5 hT5
  have hTD := hT.inter step.levels
  refine ⟨T ∩ D.W.eligible, ⟨fun _ h => h.2, hTD.2⟩, ?_⟩
  intro μ hμ hD J Kf h hm
  obtain ⟨f, hf, hc, hb⟩ := H μ hμ.1 hD J Kf h hm
  let a : MarkedArrow K _ C.W p (step.axis J).pair (step.axis Kf).pair :=
    { onX := CubeScheme.Layer.lowerSystemArrow (L := step.lower) J Kf h
      onY := f
      onX_arrow := step.lower_permitted working h hm
      onY_arrow := hf
      comm := hc
      markMap := (p.arity _ (step.lower.obj J)).trans (p.arity _ (step.lower.obj Kf)).symm
      preserves_mark := hb }
  let g : step.LayerArrows J Kf := fun b => match b with | false => a.onX | true => a.onY
  have hv : step.VerticalComm g := by
    intro s y
    exact DFunLike.congr_fun (congrArg (fun z => z.onVertex s) hc) y
  refine ⟨step.glue g hv, step.glue_permitted a rfl hv, ?_⟩
  intro s hs x
  have hface : step.lower.vmap (⟨∅⟩ : (cubeShape.{u} 0).Vertex) = ⟨s⟩ := by
    apply ULift.ext
    rw [step.lower.face, IsProper.fin_one_eq_empty hs]
    simp [CubeScheme.layerFace]
  have hlow : ∀ (v : (cubeShape.{u} 0).Vertex) (y),
      (step.glue g hv).onVertex (step.lower.vmap v) y =
        h.onFace (step.lower.lower_vmap_proper v) y := by
    intro v y
    apply (step.lower.iso Kf v).injective
    refine (step.glue_lower g hv v y).trans ?_
    change step.lower.iso Kf v
        (h.onFace _ ((step.lower.iso J v).symm (step.lower.iso J v y))) = _
    rw [Language.Equiv.symm_apply_apply]
  have hlow' : ∀ (w : (cubeShape.{u} 1).Vertex)
      (hw : step.lower.vmap (⟨∅⟩ : (cubeShape.{u} 0).Vertex) = w)
      (hp : IsProper w.down) (y),
      (step.glue g hv).onVertex w y = h.onFace hp y := by
    rintro w rfl hp y
    exact hlow _ y
  exact hlow' ⟨s⟩ hface hs x

end
end AEC
