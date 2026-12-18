/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.ProjectionPrescription
import LeanPool.AbstractElementaryCategoricity.Audit.FreeFromVacuous

/-! # Projection lift prescription -/

@[expose] public section

namespace AEC.SchemeProjection

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
  {C : WorkingScheme K S} {D : WorkingScheme K S'} (P : SchemeProjection C D)

/-- Refining the source levels leaves the projected objects, charts and arrows unchanged. -/
def restrictSource {T : Set Cardinal.{u}} (hT : EligibleSubclass C.eligible T) :
    SchemeProjection (C.restrictEligible T hT.1 hT.2.1) D where
  vmap := P.vmap
  levels h := P.levels (hT.1 h)
  obj := P.obj
  iso := P.iso
  arr := P.arr
  arr_comm := P.arr_comm
  arr_permitted := P.arr_permitted

/-- Construct the lifted prescription, including mixed tied stationarity, on one common
eligible refinement. Only the projected prescription is input. The source needs a vertex
to read the inequality between the levels of an arrow (for cubes, take the empty face). -/
theorem exists_liftPrescription [CategoricalUnbounded K] (v : S.Vertex)
    (hC : IsWorkingPackage C) (hD : IsWorkingPackage D) (cmp : P.Comparison)
    (T₀ : Set Cardinal.{u}) (h₀ : EligibleSubclass C.eligible T₀)
    (r : StationaryPrescription K S' D) (hr : r.TiedAlongGeneral) :
    ∃ T, ∃ hT : EligibleSubclass T₀ T,
      ∃ p : StationaryPrescription K S (C.restrictEligible T (hT.trans h₀).1 hT.2.1),
        (P.restrictSource (hT.trans h₀)).LiftsPrescription p r ∧
        p.CommutesWithIso ∧ p.TiedAlongGeneral := by
  classical
  obtain ⟨U, hU, onto⟩ := P.surjectiveOnTypes hC hD T₀ h₀
  obtain ⟨V, hV, _, arrows⟩ := P.retainedPrescription_arrows hC hD cmp T₀ h₀ hr
  let T := U ∩ V
  have hT : EligibleSubclass T₀ T := hU.inter hV
  have hCT := hT.trans h₀
  let C' := C.restrictEligible T hCT.1 hCT.2.1
  let π := P.restrictSource hCT
  have reps (μ) (hμ : μ ∈ T) (X : C'.Object μ hμ) :
      ∃ t : P.RetainedOver (hCT.1 hμ) X, ∃ e : t.idx ≃ Fin r.n,
        t.ν = μ ∧ SameGaloisType t.toProj (r.assign _ (P.obj X))
          (e.trans (r.arity _ _).symm) (Equiv.refl _) := by
    let b := r.assign (P.levels (hCT.1 hμ)) (P.obj X)
    let eb := r.arity (P.levels (hCT.1 hμ)) (P.obj X)
    have : Finite b.idx := Finite.of_equiv _ eb.symm
    obtain ⟨t, e, ht, he⟩ := onto μ hμ.1 (hCT.1 hμ) X b
      ((Cardinal.lt_aleph0_of_finite b.idx).trans_le (C'.eligible_infinite μ hμ))
    refine ⟨t, e.trans eb, ht, ?_⟩
    simpa [eb, Equiv.trans_assoc] using he
  choose t pos lev proj using reps
  let a {μ} (hμ : μ ∈ T) (X : C'.Object μ hμ) : π.RetainedOver hμ X :=
    let b := t μ hμ X
    ⟨b.ν, (lev μ hμ X).symm ▸ hμ, b.host, b.incl, b.incl_arrow, b.idx, b.val⟩
  have along {μ ν} (hμ : μ ∈ T) (hν : ν ∈ T) (X : C'.Object μ hμ) (Y : C'.Object ν hν)
      (f : SystemArrow K S (C'.asSystem hμ X) (C'.asSystem hν Y)) (hf : C'.permitted X Y f) :
      let e := (pos μ hμ X).trans (pos ν hν Y).symm
      SameGaloisType (a hμ X).toFull ((a hν Y).toFull.restrict f hf) e (Equiv.refl _) ∧
        General.IsTiedFreeMixed f (a hμ X).toFull (a hν Y).toFull e := by
    intro e
    have hle : μ ≤ ν := by
      rw [← C'.vertex_card hμ X v, ← C'.vertex_card hν Y v]
      exact Cardinal.mk_le_of_injective (f.onVertex v).injective
    have h := arrows μ hμ.2 ν hν.2 hle X Y f hf (t μ hμ X) (t ν hν Y)
      (pos μ hμ X) (pos ν hν Y) (lev μ hμ X) (lev ν hν Y) (proj μ hμ X) (proj ν hν Y)
    constructor
    · obtain ⟨ρ, hρ, Z, i, j, hi, hj, square, vals⟩ := h.1
      -- The original common host need not belong to T. Move the entire square to one that does.
      obtain ⟨κ, hlt, hκ⟩ := hT.2.1 (Order.succ ρ)
      obtain ⟨Z', g, hg⟩ := C.liftBase hC hρ (hCT.1 hκ) ((Order.lt_succ ρ).trans_le hlt) Z
      refine ⟨κ, hκ, Z', i.comp g, j.comp g, C.comp _ _ hi hg, C.comp _ _ hj hg, ?_, ?_⟩
      · intro w
        ext x
        exact congrArg (g.onVertex w) (DFunLike.congr_fun (square w) x)
      · intro k
        exact congrArg g.mapOcc (vals k)
    · intro seq ι Z Z0 hlen hι hιμ move
      have joint {β : Type u} (zs : β → Occurrence K S (C'.asSystem hμ X)) :
          typeJoint (p := (a hμ X).toFull) zs = typeJoint (p := (t μ hμ X).toFull) zs := by
        funext k
        cases k <;> rfl
      let seq₀ : ApproximationSequence (t μ hμ X).toFull :=
        ⟨seq.τ, seq.κIndex, seq.family, seq.concat_bounded,
          fun zs hz => by rw [← joint zs]; exact seq.few_exceptions zs hz⟩
      rw [joint Z0]
      exact h.2 seq₀ Z Z0 hlen hι hιμ move
  let p : StationaryPrescription K S C' :=
    { n := r.n
      assign := fun hμ X => (a hμ X).toFull
      arity := fun hμ X => pos _ hμ X
      assign_level := fun hμ X => lev _ hμ X
      along := fun {μ ν hμ hν X Y} f hf =>
        ⟨_, (Audit.isFreeLift_iff_sameGaloisType_restrict _ _ f hf _).2
          (along hμ hν X Y f hf).1⟩ }
  refine ⟨T, hT, p, ⟨rfl, ?_⟩, fun X Y f hf _ => (along _ _ X Y f hf).1,
    fun X Y f hf => along _ _ X Y f hf⟩
  intro μ hμ X
  refine ⟨a hμ X, pos μ hμ X, lev μ hμ X, ?_, ?_⟩
  · change SameGaloisType (a hμ X).toFull (a hμ X).toFull
      ((pos μ hμ X).trans (pos μ hμ X).symm) (Equiv.refl _)
    rw [Equiv.self_trans_symm]
    exact SameGaloisType.refl _
  · change SameGaloisType (t μ hμ X).toProj (r.assign _ (P.obj X))
      (((pos μ hμ X).trans (finCongr rfl)).trans (r.arity _ _).symm) (Equiv.refl _)
    simpa using proj μ hμ X

end AEC.SchemeProjection
