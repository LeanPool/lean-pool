/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82OrbitSameLevelJointEmpty
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82OrbitSameLevelJointPos

/-!
For each bounded t in the first upper object, Lemma 7.2 therefore says that its joint type with the
mark in the second base is the free extension of its old joint type.
An empty list is the mark after reindexing. A nonempty list holds on the testing tail.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_82_orbit_same_level_joint {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K]
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
      (hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
        M.μ ∈ T → M.μ = N.μ →
        AEC.General.IsTiedFreeMixed f.onX
          (asTuple M.incl M.incl_arrow M.b)
          (asTuple N.incl N.incl_arrow (fun k => N.b (f.markMap k)))
          (Equiv.refl M.bIdx) →
        ∀ {ι : Type u} (t₁ t₂ : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
          PairOrbitEq M M (Equiv.refl _) t₁ t₂ →
          AEC.General.IsTiedFreeMixed f.onX
            (asTuple M.incl M.incl_arrow (seqJoint M.b t₁))
            (asTuple N.incl N.incl_arrow
              (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₁ i))))
            (Equiv.refl (M.bIdx ⊕ ι)) := by
  obtain ⟨T, hE, hpos⟩ :=
    infra_82_orbit_same_level_joint_pos W P hpack harr hiso R hR
  refine ⟨T, hE, ?_⟩
  intro M N f hMT hlev hMark ι t₁ t₂ hι horb
  by_cases hEmpty : IsEmpty ι
  · exact infra_82_orbit_same_level_joint_empty W P hpack harr hiso R hR
      M N f (hE.1 hMT) hMark t₁ hι hEmpty
  · exact hpos M N f hMT hlev hMark t₁ t₂ hι (not_isEmpty_iff.mp hEmpty) horb

end
end AEC
