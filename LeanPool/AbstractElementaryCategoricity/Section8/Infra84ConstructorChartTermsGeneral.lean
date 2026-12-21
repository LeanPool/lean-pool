/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma84Layout

/-!
Term-level consequences of the constructor's strip chart: the two sides are generated
by their template charts, and the inclusion from the upper base is the template edge.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

theorem Infra84Built.exists_AH_templateTerm {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F) (v : S.Vertex)
    (a : ((W.asSystem B.base.hμ B.AH).obj v).carrier) :
    ∃ t : ((@TermTemplate.present K S.doubled B.D.template B.H' B.linH' B.neH').obj
      (Sum.inl v)).carrier,
      @Lemma83Data.eX K S W P B.D B.H' B.linH' B.wfH' B.neH' B.hH' v t = a := by
  let : LinearOrder B.H' := B.linH'
  let : WellFoundedLT B.H' := B.wfH'
  let : Nonempty B.H' := B.neH'
  simpa [Infra84Built.AH, Infra84Built.base] using
    (B.D.eX B.H' B.hH' v).surjective a


/-- In the canonical strip construction, both layout legs are read in the same
`D.template` Y-chart at `I'`. The U-range is the transported Y-chart over `f`; the
AH-range is the template edge applied to the X-chart over `I'`. -/
theorem infra84_canonical_two_leg_ranges {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (D : Lemma83Data W P) {M : MarkedPair K S W P}
    {I I' : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [LinearOrder I'] [WellFoundedLT I'] [Nonempty I']
    (hI : #I ∈ D.T) (hI' : #I' ∈ D.T) (f : I ↪o I')
    (pres : MarkedArrow K S W P M (D.val I hI))
    (hpresY : ∀ v, Function.Bijective (pres.onY.onVertex v))
    (step : MarkedArrow K S W P (D.val I hI) (D.val I' hI'))
    (hstepY : ∀ v x, step.onY.onVertex v (D.eY I hI v x) =
      D.eY I' hI' v
        ((D.template.onOrder f).onVertex (Sum.inr v) x)) :
    (∀ (v : S.Vertex) (u : ((W.asSystem M.hμ M.Y).obj v).carrier),
      ∃ t : ((D.template.present I).obj (Sum.inr v)).carrier,
      (SystemArrow.comp pres.onY step.onY).onVertex v u =
        D.eY I' hI' v ((D.template.onOrder f).onVertex (Sum.inr v) t)) ∧
    (∀ (v : S.Vertex) (t : ((D.template.present I).obj (Sum.inr v)).carrier), ∃ u,
      (SystemArrow.comp pres.onY step.onY).onVertex v u =
        D.eY I' hI' v ((D.template.onOrder f).onVertex (Sum.inr v) t)) ∧
    (∀ (v : S.Vertex)
      (a : ((W.asSystem (D.val I' hI').hμ (D.val I' hI').X).obj v).carrier),
      ∃ x : ((D.template.present I').obj (Sum.inl v)).carrier,
        (D.val I' hI').incl.onVertex v a =
          D.eY I' hI' v
            ((D.template.present I').edge
              (show S.doubled.specified (Sum.inl v) (Sum.inr v) from rfl) x)) ∧
    (∀ (v : S.Vertex) (x : ((D.template.present I').obj (Sum.inl v)).carrier), ∃ a,
      (D.val I' hI').incl.onVertex v a =
        D.eY I' hI' v
          ((D.template.present I').edge
            (show S.doubled.specified (Sum.inl v) (Sum.inr v) from rfl) x)) := by
  have htransport (v : S.Vertex) (u : ((W.asSystem M.hμ M.Y).obj v).carrier)
      (x : ((D.template.present I).obj (Sum.inr v)).carrier)
      (hu : pres.onY.onVertex v u = D.eY I hI v x) :
      (SystemArrow.comp pres.onY step.onY).onVertex v u =
        D.eY I' hI' v
          ((D.template.onOrder f).onVertex (Sum.inr v) x) := by
    change step.onY.onVertex v (pres.onY.onVertex v u) = _
    rw [hu]
    exact hstepY v x
  have hedge (v : S.Vertex) (x : ((D.template.present I').obj (Sum.inl v)).carrier) :
      (D.val I' hI').incl.onVertex v (D.eX I' hI' v x) =
        D.eY I' hI' v
          ((D.template.present I').edge
            (show S.doubled.specified (Sum.inl v) (Sum.inr v) from rfl) x) :=
    (D.values I' hI').2.1 v x
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v u
    let x := (D.eY I hI v).symm (pres.onY.onVertex v u)
    refine ⟨x, ?_⟩
    calc
      _ = (SystemArrow.comp pres.onY step.onY).onVertex v
          u := rfl
      _ = _ := htransport v u x ((D.eY I hI v).apply_symm_apply _).symm
  · intro v t
    obtain ⟨u, hu⟩ := (hpresY v).2 (D.eY I hI v t)
    refine ⟨u, ?_⟩
    calc
      _ = (SystemArrow.comp pres.onY step.onY).onVertex v
          u := rfl
      _ = _ := htransport v u t hu
  · intro v a
    let x := (D.eX I' hI' v).symm a
    refine ⟨x, ?_⟩
    calc
      _ = (D.val I' hI').incl.onVertex v (D.eX I' hI' v x) :=
        congrArg ((D.val I' hI').incl.onVertex v)
          ((D.eX I' hI' v).apply_symm_apply _).symm
      _ = _ := hedge v x
  · intro v x
    refine ⟨D.eX I' hI' v x, ?_⟩
    exact hedge v x

end
end AEC
