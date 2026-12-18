/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82OrbitSameLevelJointEmpty

/-!
An empty extra list does not change the mark. Tied freeness of the mark along a
mixed-level arrow is tied freeness of its joint with that empty list: the joint is the
mark reindexed along `bIdx ⊕ ι ≃ bIdx`, and the mark matching is `markMap`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_82_mixed_preserve_lift_mark {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
      (hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
      M.μ ∈ R →
      AEC.General.IsTiedFreeMixed f.onX
        (asTuple M.incl M.incl_arrow M.b)
        (asTuple N.incl N.incl_arrow (fun k => N.b (f.markMap k)))
        (Equiv.refl M.bIdx) →
      ∀ {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y)),
        #ι < M.μ → IsEmpty ι →
        AEC.General.IsTiedFreeMixed f.onX
          (asTuple M.incl M.incl_arrow (seqJoint M.b t))
          (asTuple N.incl N.incl_arrow
            (seqJoint N.b (fun i => f.onY.mapOcc (t i))))
          (Equiv.sumCongr f.markMap (Equiv.refl ι)) := by
  intro M N f hMR hMark ι t hι hE
  have hJ := infra_82_orbit_same_level_joint_empty W P hpack harr hiso R hR
    M N f hMR hMark t hι hE
  intro seq β Z Z0 hlong hβτ hβ hmove
  have h := hJ seq Z Z0 hlong hβτ hβ hmove
  have hAnch :
      AEC.General.infra612Anchored (Equiv.refl (M.bIdx ⊕ ι))
        (asTuple N.incl N.incl_arrow
          (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t i)))).incl
        (asTuple N.incl N.incl_arrow
          (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t i)))).val Z =
      AEC.General.infra612Anchored (Equiv.sumCongr f.markMap (Equiv.refl ι))
        (asTuple N.incl N.incl_arrow
          (seqJoint N.b (fun i => f.onY.mapOcc (t i)))).incl
        (asTuple N.incl N.incl_arrow
          (seqJoint N.b (fun i => f.onY.mapOcc (t i)))).val Z := by
    funext s
    cases s with
    | inl x =>
      cases x with
      | inl k => rfl
      | inr i => exact IsEmpty.elim hE i
    | inr _ => rfl
  exact hAnch ▸ h

end
end AEC
