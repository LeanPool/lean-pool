/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.ProjectionLiftPrescription

/-! # Increment refinement -/

@[expose] public section

namespace AEC.CubeScheme

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ}

/-- Refining the eligible levels does not change the faces or the specified marks. -/
def restrictLevels (C : CubeScheme K n) {T : Set Cardinal.{u}}
    (hT : EligibleSubclass C.W.eligible T) : CubeScheme K n where
  W := C.W.restrictEligible T hT.1 hT.2.1
  edge_refl hμ := C.edge_refl (hT.1 hμ)
  edge_trans hμ := C.edge_trans (hT.1 hμ)
  markData := ⟨C.markData.Label, C.markData.idx, C.markData.dat, C.markData.lab⟩

theorem IsMarked.restrictLevels {C : CubeScheme K n} (m : C.IsMarked)
    {T : Set Cardinal.{u}} (hT : EligibleSubclass C.W.eligible T) :
    (C.restrictLevels hT).IsMarked := by
  refine ⟨isWorkingPackage_of_core (m.package.core.restrictEligible T hT.1 hT.2.1) ?_,
    fun μ hμ => m.nonempty μ (hT.1 hμ), fun μ hμ => m.working μ (hT.1 hμ),
    fun X Y f => m.arrows X Y f, fun X Y f => m.componentwiseIso X Y f,
    ⟨Set.Subset.rfl, hT.2⟩, ?_⟩
  · obtain ⟨N⟩ := m.package.presentations.exists_data
    exact ⟨⟨N.fs⟩, N.fs, fun hμ => N.pres (hT.1 hμ), fun hμ => N.e (hT.1 hμ),
      fun hμ => N.e_edge (hT.1 hμ), fun hμ hν => N.arrow (hT.1 hμ) (hT.1 hν),
      fun hμ => N.onto (hT.1 hμ), fun hμ hν => N.natural (hT.1 hμ) (hT.1 hν)⟩
  · obtain ⟨fs, N, ft, l, hl, fix⟩ := m.ddFixed
    let N' : General.NaturalPresentation (C.restrictLevels hT).W fs (fun I _ => IsPadded I) :=
      { adm_mono := N.adm_mono
        adm_padded := N.adm_padded
        pres := fun hμ => N.pres (hT.1 hμ)
        e := fun hμ => N.e (hT.1 hμ)
        e_edge := fun hμ => N.e_edge (hT.1 hμ)
        arrow := fun hμ hν => N.arrow (hT.1 hμ) (hT.1 hν)
        natural := fun hμ hν => N.natural (hT.1 hμ) (hT.1 hν) }
    exact ⟨fs, N', ft, l, hl, fun hμ => fix (hT.1 hμ)⟩

variable {C : CubeScheme K n} {D : CubeScheme K (n + 1)}
  {p : StationaryPrescription K _ C.W} {T : Set Cardinal.{u}}

/-- Restrict the layer map to objects over an eligible subclass of cardinals. -/
def Layer.restrictLevels {b} (L : Layer D C b) (hT : EligibleSubclass D.W.eligible T) :
    Layer (D.restrictLevels hT) C b where
  toSchemeProjection := L.toSchemeProjection.restrictSource hT
  face := L.face
  edge := fun A => L.edge A

/-- Keep the source cube and prescription fixed and restrict only the output. Coverage
still ranges over every marked pair at each retained level, not just the chosen objects. -/
def Increment.restrictLevels (step : Increment C D p) (hT : EligibleSubclass D.W.eligible T) :
    Increment C (D.restrictLevels hT) p where
  levels := hT.trans step.levels
  lower := step.lower.restrictLevels hT
  upper := step.upper.restrictLevels hT
  lower_comparison := by
    intro μ ν hμ hν X Y α xs ys hx hy
    exact step.lower_comparison X Y xs ys hx hy
  axis := fun A => let m := step.axis A
    ⟨m.incl, m.permitted, m.vertical, m.mark, m.realizes, m.dominated⟩
  covers := fun M h => step.covers M (hT.1 h)
  arrows := fun A B f => step.arrows A B f
  markLabel := step.markLabel
  markLabel_injective := step.markLabel_injective
  markIdx := step.markIdx
  mark_lower := step.mark_lower
  mark_upper := step.mark_upper
  mark_axis := step.mark_axis

end AEC.CubeScheme
