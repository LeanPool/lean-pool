/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.IncrementTransfer
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra86PairSystem

/-! # Deletion cover -/

@[expose] public section

namespace AEC.CubeScheme.Increment

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {C : CubeScheme K n}
  {D : CubeScheme K (n + 1)} {p : StationaryPrescription K _ C.W}
  (step : Increment C D p)

/-- A cover identifies the given pair with the two actual layers of one increment object. -/
structure Cover (M : MarkedPair K _ C.W p) (h : M.μ ∈ D.W.eligible) where
  /-- The object of the larger cube scheme covering the chosen marked pair. -/
  obj : D.W.Object M.μ h
  /-- The marked identification of the given pair with the axis pair of the cover. -/
  iso : MarkedArrow K _ C.W p M (step.axis obj).pair
  pos : iso.markMap = (M.realEq.trans (p.arity _ M.X)).trans (p.arity _ (step.lower.obj obj)).symm
  bijX : ∀ v, Function.Bijective (iso.onX.onVertex v)
  bijY : ∀ v, Function.Bijective (iso.onY.onVertex v)

/-- Choose a covering object in the higher-dimensional cube. -/
noncomputable def cover (M : MarkedPair K _ C.W p) (h : M.μ ∈ D.W.eligible) : step.Cover M h :=
  let e := step.covers M h
  ⟨e.choose, e.choose_spec.choose, e.choose_spec.choose_spec.1,
    e.choose_spec.choose_spec.2.1, e.choose_spec.choose_spec.2.2⟩

namespace Cover

variable {step} {M N : MarkedPair K _ C.W p} {h : M.μ ∈ D.W.eligible} {k : N.μ ∈ D.W.eligible}
  (A : step.Cover M h) (B : step.Cover N k) (a : MarkedArrow K _ C.W p M N)

/-- Transfer a marked comparison between covers using their identifications with the same pair. -/
noncomputable def conjugate : MarkedArrow K _ C.W p (step.axis A.obj).pair (step.axis B.obj).pair :=
  infra82MarkedCompGeneral (A.iso.inverse A.bijX A.bijY) (infra82MarkedCompGeneral a B.iso)

theorem conjugate_pos (ha : a.markMap = (M.realEq.trans (p.arity _ M.X)).trans
    (N.realEq.trans (p.arity _ N.X)).symm) :
    (A.conjugate B a).markMap =
      (p.arity _ (step.lower.obj A.obj)).trans (p.arity _ (step.lower.obj B.obj)).symm := by
  change A.iso.markMap.symm.trans (a.markMap.trans B.iso.markMap) = _
  rw [A.pos, B.pos, ha]
  ext j
  let x := M.realEq.trans (p.arity _ M.X)
  let y := N.realEq.trans (p.arity _ N.X)
  let z := (p.arity _ (step.lower.obj A.obj)) j
  change (p.arity _ (step.lower.obj B.obj)).symm (y (y.symm (x (x.symm z)))) = _
  rw [x.apply_symm_apply, y.apply_symm_apply]
  rfl

/-- Conjugate on each layer and glue. The source and target need not be at the same level. -/
noncomputable def arrow : SystemArrow K _ (D.W.asSystem h A.obj) (D.W.asSystem k B.obj) :=
  step.glue _ (step.verticalComm_of_markedArrow (A.conjugate B a))

theorem arrow_permitted (ha : a.markMap = (M.realEq.trans (p.arity _ M.X)).trans
    (N.realEq.trans (p.arity _ N.X)).symm) : D.W.permitted A.obj B.obj (A.arrow B a) :=
  step.glue_permitted _ (A.conjugate_pos B a ha) _

end Cover
end AEC.CubeScheme.Increment
